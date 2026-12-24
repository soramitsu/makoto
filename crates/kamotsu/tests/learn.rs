//! Exercise the learner as an untrusted source producer, then use the ordinary
//! checker and interpreter on the published library without its fit report.

mod common;
#[path = "learn/automatic.rs"]
mod automatic;
#[path = "learn/warm_start.rs"]
mod warm_start;
#[path = "learn/warm_wide.rs"]
mod warm_wide;
#[path = "learn/bit_tree.rs"]
mod bit_tree;
#[path = "learn/counts.rs"]
mod counts;
#[path = "learn/equivalence_modes.rs"]
mod equivalence_modes;
#[path = "learn/exact.rs"]
mod exact;
#[path = "learn/feature_graphs.rs"]
mod feature_graphs;
#[path = "learn/fold_extra.rs"]
mod fold_extra;
#[path = "learn/independent.rs"]
mod independent;
#[path = "learn/minimize.rs"]
mod minimize;
#[path = "learn/outputs.rs"]
mod outputs;
#[path = "learn/owned_outputs.rs"]
mod owned_outputs;
#[path = "learn/refinement.rs"]
mod refinement;
#[path = "learn/refine_loops.rs"]
mod refine_loops;
#[path = "learn/refine_contracts.rs"]
mod refine_contracts;
#[path = "learn/refine_search.rs"]
mod refine_search;
#[path = "learn/refine_policy.rs"]
mod refine_policy;

#[path = "learn/semantic_state.rs"]
mod semantic_state;
#[path = "learn/sequence.rs"]
mod sequence;
#[path = "learn/stream.rs"]
mod stream;
#[path = "learn/stop.rs"]
mod stop;
#[path = "learn/predicate.rs"]
mod predicate;
#[path = "learn/fusion.rs"]
mod fusion;
#[path = "learn/function.rs"]
mod function;
#[path = "learn/generalize.rs"]
mod generalize;
#[path = "learn/custom_stop.rs"]
mod custom_stop;
#[path = "learn/shapes.rs"]
mod shapes;

use common::{copy_package, edit, kamotsu_without_lean as kamotsu, repo, Dir, Run};
use serde_json::Value;
use std::fs;
use std::path::{Path, PathBuf};

const TONE: &[&str] = &[
    "--item",
    "tone::exact",
    "--as",
    "tone::preview",
    "--max-error",
    "1",
];
const SEARCH: &[&str] = &["--item", "search::binary_search", "--as", "search::lookup"];

fn fixture(tmp: &Dir) -> PathBuf {
    let pkg = tmp.path().join("original");
    fs::create_dir(&pkg).unwrap();
    copy_package(&repo().join("examples/learn"), &pkg);
    pkg
}

fn learn(pkg: &Path, args: &[&str], out: &Path) -> Run {
    let mut command = vec!["learn"];
    command.extend_from_slice(args);
    command.extend(["--out", out.to_str().unwrap()]);
    kamotsu(pkg, &command)
}

fn success(run: Run) {
    assert_eq!(run.code, 0, "{}\n{}", run.summary(), run.stderr);
}

fn report(pkg: &Path, item: &str, candidate: &str) -> Value {
    let info: Value = serde_json::from_slice(&fs::read(pkg.join("learn.json")).unwrap()).unwrap();
    assert_eq!(info["schema"], "makoto.learn.v1");
    assert_eq!(info["item"], item);
    assert_eq!(info["as"], candidate);
    assert!(info["proof"]["obligations"].as_u64().unwrap() > 0);
    info
}

fn same_file(a: &Path, b: &Path, file: &str) {
    assert_eq!(
        fs::read(a.join(file)).unwrap(),
        fs::read(b.join(file)).unwrap(),
        "{file}"
    );
}

#[test]
fn both_models_compose_without_changing_the_inputs_or_contracts() {
    let tmp = Dir::new("learn-compose");
    let original = fixture(&tmp);
    let first = tmp.path().join("tone");
    let both = tmp.path().join("both");
    let example = repo().join("examples/learn");
    let keys = example.join("keys.json");
    let optimize = &["--optimize", "latency"][..];
    let run = learn(&original, &[TONE, optimize].concat(), &first);
    let record = run.record("learn").cloned();
    success(run);
    let tone = report(&first, "tone::exact", "tone::preview");
    assert_eq!(record.unwrap()["report"], tone);
    assert_eq!(tone["model"]["divisor"], 256);
    assert_eq!(tone["validation"]["inputs"], 65536);
    assert_eq!(tone["validation"]["max_error"], 1);
    success(kamotsu(&first, &["check"]));

    let pin = tone["review_digest"].as_str().unwrap();
    let search = [
        SEARCH,
        &["--keys", keys.to_str().unwrap(), "--expect-review", pin],
        optimize,
    ]
    .concat();
    success(learn(&first, &search, &both));
    let info = report(&both, "search::binary_search", "search::lookup");
    assert_eq!(info["model"]["divisor"], 1000);
    assert_eq!(info["validation"]["direct_hits"], 32);
    assert_eq!(info["proof"]["assumptions"], 0);
    assert_eq!(info["review_digest"], pin);
    assert_eq!(info["input_sources"], tone["output_sources"]);
    assert_eq!(report(&first, "tone::exact", "tone::preview"), tone);
    for file in ["Kamotsu.toml", "src/search.spec.mkt", "src/tone.spec.mkt"] {
        for pkg in [&original, &first, &both] {
            same_file(&example, pkg, file);
        }
    }
    same_file(&example, &original, "src/tone.mkt");
    same_file(&example, &original, "src/search.mkt");
    same_file(&original, &first, "src/search.mkt");
    same_file(&first, &both, "src/tone.mkt");
    assert!(!original.join("learn.json").exists());
    assert!(fs::read_to_string(both.join("src/tone.mkt"))
        .unwrap()
        .contains("x / 256"));
    assert!(fs::read_to_string(both.join("src/search.mkt"))
        .unwrap()
        .contains("target / 1000"));
    fs::remove_file(both.join("learn.json")).unwrap();
    success(kamotsu(&both, &["check"]));
    success(kamotsu(&both, &["test"]));
}

#[test]
fn the_fitted_stride_depends_on_the_keys() {
    let tmp = Dir::new("learn-stride");
    let pkg = fixture(&tmp);
    let out = tmp.path().join("out");
    let keys = tmp.path().join("keys.json");
    // The first two ranks require a divisor strictly above 12 and at most 13.
    let values: Vec<u32> = (0u32..32).map(|i| (13 * i).max(12)).collect();
    fs::write(&keys, serde_json::to_vec(&values).unwrap()).unwrap();
    let args = [SEARCH, &["--keys", keys.to_str().unwrap()]].concat();
    success(learn(&pkg, &args, &out));
    let info = report(&out, "search::binary_search", "search::lookup");
    assert_eq!(info["model"]["divisor"], 13);
    assert!(fs::read_to_string(out.join("src/search.mkt"))
        .unwrap()
        .contains("target / 13"));
    // The contract admits all three matches. Observe the actual returned index
    // when the prediction hits either end of a run, or an unrelated key.
    use makoto_core::{FnId, IntTy, QName};
    use makoto_interp::{Interpreter, Outcome, Value};
    let package = kamotsu::load(&out).unwrap();
    let program = package.program();
    let id = FnId(
        program
            .fns
            .iter()
            .position(|f| f.name == QName::new("search", "lookup"))
            .unwrap() as u32,
    );
    let interpreter = Interpreter::new(program).unwrap();
    for (keys, needle, index) in [
        ([2, 2, 2], 2, 1),
        ([26, 26, 26], 26, 1),
        ([0, 19, 24], 24, 2),
    ] {
        let inputs = [
            Value::Array(
                keys.into_iter()
                    .map(|x| Value::int(x, IntTy::U32))
                    .collect(),
            ),
            Value::int(needle, IntTy::U32),
        ];
        let run = interpreter
            .run_function(id, &inputs, &[], &mut std::io::sink())
            .unwrap();
        assert!(run.contracts_ok());
        assert_eq!(
            run.outcome,
            Outcome::Returned(Value::Option(Some(Box::new(Value::int(
                index,
                IntTy::Usize
            )))))
        );
    }
}

#[test]
fn malformed_options_and_invalid_keys_publish_nothing() {
    let tmp = Dir::new("learn-invalid");
    let pkg = fixture(&tmp);
    let out = tmp.path().join("out");
    for args in [
        vec!["--item", "tone::exact"],
        [TONE, &["--optimize", "unknown"]].concat(),
        [TONE, &["--unexpected"]].concat(),
    ] {
        let run = learn(&pkg, &args, &out);
        assert_eq!(run.code, 2, "{args:?}: {}", run.summary());
        assert!(!out.exists());
    }
    let keys = tmp.path().join("keys.json");
    let args = [SEARCH, &["--keys", keys.to_str().unwrap()]].concat();
    for input in ["[", "[]", "[7, 4]", "[4, 4]", "[0, -1]", "[0, 4294967296]"] {
        fs::write(&keys, input).unwrap();
        let run = learn(&pkg, &args, &out);
        assert_eq!(run.code, 1, "{input}: {}", run.summary());
        assert!(!out.exists());
    }
}

#[test]
fn duplicate_training_keys_keep_their_rank_but_always_defer_to_the_teacher() {
    let tmp = Dir::new("learn-duplicates");
    let pkg = fixture(&tmp);
    let keys = tmp.path().join("keys.json");
    fs::write(&keys, "[9,10,20,20,40]").unwrap();
    let args = [SEARCH, &["--keys", keys.to_str().unwrap()]].concat();
    let out = tmp.path().join("out");
    success(learn(&pkg, &args, &out));
    let info = report(&out, "search::binary_search", "search::lookup");
    assert_eq!(info["model"]["divisor"], 10);
    assert_eq!(info["model"]["observations"], 3);
    assert_eq!(info["validation"]["direct_hits"], 3);
    assert_eq!(info["validation"]["inputs"], 5);
}

#[test]
fn a_different_channel_and_default_destination_use_the_selected_names() {
    let tmp = Dir::new("learn-divisor");
    let pkg = fixture(&tmp);
    fs::write(
        pkg.join("src/tone.spec.mkt"),
        "pub fn convert(raw: u16) -> u8 ensures result == (raw as int) / 300;\n\
         pub fn fast(pixel: u16) -> u8 ensures result == (pixel as int) / 300;\n\
         example convert(299) admits 0;\n\
         example convert(300) forbids 0;\n\
         example fast(300) admits 1;\n\
         example fast(299) forbids 1;\n",
    )
    .unwrap();
    fs::write(
        pkg.join("src/tone.mkt"),
        "pub fn convert(raw: u16) -> u8 { (raw / 300) as u8 }\n\
         pub fn fast(pixel: u16) -> u8 { convert(pixel) }\n",
    )
    .unwrap();
    let args = [
        "learn",
        "--item",
        "tone::convert",
        "--as",
        "tone::fast",
        "--max-error",
        "0",
    ];
    success(kamotsu(&pkg, &args));
    let out = pkg.join("target/learn/tone-fast");
    let info = report(&out, "tone::convert", "tone::fast");
    assert_eq!(info["model"]["divisor"], 300);
    assert_eq!(info["validation"]["exact"], 65536);
    assert!(fs::read_to_string(out.join("src/tone.mkt"))
        .unwrap()
        .contains("pixel / 300"));
    success(kamotsu(&pkg, &["check"]));
}

#[test]
fn invalid_fits_and_output_paths_leave_the_input_package_loadable() {
    let tmp = Dir::new("learn-preserve");
    let pkg = fixture(&tmp);
    let mut exact = TONE.to_vec();
    *exact.last_mut().unwrap() = "0";
    let out = tmp.path().join("out");
    let run = learn(&pkg, &exact, &out);
    assert!(run.has_error("K0603"), "{}", run.summary());
    assert!(!out.exists());
    let wrong_pin = format!("sha256:{}", "0".repeat(64));
    let run = learn(
        &pkg,
        &[TONE, &["--expect-review", &wrong_pin]].concat(),
        &out,
    );
    assert_eq!(run.code, 1, "{}", run.summary());
    assert!(!out.exists());
    for path in [
        "Kamotsu.lock",
        "src/app.mkt",
        "proofs/child",
        "Kotowari.toml",
    ] {
        let out = pkg.join(path);
        let run = learn(&pkg, TONE, &out);
        assert!(run.has_error("K0603"), "{}", run.summary());
        assert!(!out.exists());
    }
    success(kamotsu(&pkg, &["check"]));
}

#[test]
fn missing_teachers_and_incompatible_signatures_are_rejected() {
    let tmp = Dir::new("learn-signature");
    let pkg = fixture(&tmp);
    let out = tmp.path().join("out");
    for item in ["tone::missing", "search::binary_search"] {
        let mut args = TONE.to_vec();
        args[1] = item;
        let run = learn(&pkg, &args, &out);
        assert_eq!(run.code, 1, "{item}: {}", run.summary());
        assert!(!out.exists());
    }
}

#[test]
fn an_unproved_teacher_is_refused_even_when_its_samples_fit() {
    let tmp = Dir::new("learn-teacher");
    let pkg = fixture(&tmp);
    let out = tmp.path().join("out");
    // This function still fits x / 256 within one, but violates exact(129).
    edit(&pkg.join("src/tone.mkt"), "+ 128", "+ 127");
    let run = learn(&pkg, TONE, &out);
    assert_eq!(run.code, 1, "{}", run.summary());
    assert!(!out.exists());
}

#[test]
fn the_requested_error_budget_cannot_override_a_stronger_postcondition() {
    let tmp = Dir::new("learn-postcondition");
    let pkg = fixture(&tmp);
    let spec = pkg.join("src/tone.spec.mkt");
    edit(
        &spec,
        "ensures result <= level(x as int) + 1\n    ensures level(x as int) <= result + 1;",
        "ensures result == level(x as int);",
    );
    edit(&spec, "preview(129) admits 0", "preview(129) forbids 0");
    // Delegation is still valid. Dividing by 256 satisfies the requested error
    // budget but violates this contract at x = 129.
    success(kamotsu(&pkg, &["check"]));
    let out = tmp.path().join("out");
    let run = learn(&pkg, TONE, &out);
    assert_eq!(run.code, 1, "{}", run.summary());
    assert!(!out.exists());
    assert_eq!(
        fs::read_dir(tmp.path()).unwrap().count(),
        1,
        "staging directory left behind"
    );
    same_file(&repo().join("examples/learn"), &pkg, "src/tone.mkt");
}

#[test]
fn an_existing_output_directory_is_never_overwritten() {
    let tmp = Dir::new("learn-existing");
    let pkg = fixture(&tmp);
    let out = tmp.path().join("out");
    fs::create_dir(&out).unwrap();
    let sentinel = out.join("learn.json");
    fs::write(&sentinel, "keep me").unwrap();
    let run = learn(&pkg, TONE, &out);
    assert_eq!(run.code, 1, "{}", run.summary());
    assert_eq!(fs::read_to_string(sentinel).unwrap(), "keep me");
    assert_eq!(fs::read_dir(out).unwrap().count(), 1);
}

#[test]
fn automatic_search_selects_distinct_models_and_replays_each_contract() {
    let tmp = Dir::new("learn-architectures");
    let mut pkg = repo().join("examples/learn-general");
    for (module, teacher, limit, kind, count) in [
        ("exposure", "band", "0", "tree", 256),
        ("contrast", "distance", "0", "relu", 65536),
        ("meter", "score", "0", "affine", 65536),
        ("calibration", "corrected", "1", "affine", 256),
    ] {
        let item = format!("{module}::{teacher}");
        let target = format!("{module}::preview");
        let out = tmp.path().join(module);
        success(learn(
            &pkg,
            &[
                "--item",
                &item,
                "--as",
                &target,
                "--max-error",
                limit,
                "--architecture",
                "auto",
                "--selection",
                "static",
            ],
            &out,
        ));
        let info = report(&out, &item, &target);
        let model = &info["model"];
        assert_eq!(model["family"], kind);
        assert_eq!(model["architecture"], "auto");
        let trials = model["trials"].as_array().unwrap();
        let picked = model["selected_trial"].as_u64().unwrap() as usize;
        assert_eq!(trials[picked]["family"], kind);
        assert!(trials[picked]["rejection"].is_null());
        assert!(model["validation_rows"].as_u64().unwrap() > 0);
        assert_eq!(info["validation"]["inputs"], count);
        assert_eq!(info["validation"]["exhaustive"], true);
        assert_eq!(
            info["validation"]["exact"],
            if limit == "0" { count } else { 128 }
        );
        if kind == "relu" {
            assert_eq!(model["hidden"].as_array().unwrap().len(), 1);
        }
        same_file(&pkg, &out, &format!("src/{module}.spec.mkt"));
        pkg = out;
    }
    success(kamotsu(&pkg, &["fmt", "--check"]));
    success(kamotsu(&pkg, &["test"]));
}

#[test]
fn proof_failure_advances_to_a_different_architecture() {
    let tmp = Dir::new("learn-advance");
    let pkg = repo().join("examples/learn-general");
    let out = tmp.path().join("tree");
    // A constant fits this permissive empirical error budget. The contract
    // requires exact bands, so a less expensive constant must be rejected.
    let args = [
        "--item",
        "exposure::band",
        "--as",
        "exposure::preview",
        "--max-error",
        "3",
        "--selection",
        "static",
    ];
    success(learn(&pkg, &args, &out));
    let info = report(&out, "exposure::band", "exposure::preview");
    assert_eq!(info["attempts"][0]["accepted"], false);
    assert_eq!(
        info["attempts"].as_array().unwrap().last().unwrap()["accepted"],
        true
    );
    assert_eq!(info["model"]["family"], "tree");
    assert_eq!(info["validation"]["max_error"], 0);
    let bad = tmp.path().join("bad");
    let run = learn(
        &pkg,
        &[&args[..], &["--architecture", "constant"]].concat(),
        &bad,
    );
    assert_eq!(run.code, 1, "{}", run.summary());
    assert!(!bad.exists());
}

#[test]
fn sampled_error_is_distinct_from_proof_and_unseen_inputs() {
    let tmp = Dir::new("learn-rows");
    let pkg = repo().join("examples/learn-general");
    let file = tmp.path().join("rows.json");
    let args = [
        "--item",
        "contrast::distance",
        "--as",
        "contrast::preview",
        "--max-error",
        "0",
        "--inputs",
        file.to_str().unwrap(),
    ];
    let out = tmp.path().join("learned");
    for invalid in [
        "[]",
        "[[1,2],[1,2]]",
        "[[1,2],[3,256]]",
        "[[1],[2]]",
        "[[0,1],[2,-1]]",
    ] {
        fs::write(&file, invalid).unwrap();
        let run = learn(&pkg, &args, &out);
        assert!(run.has_error("K0603"), "{}", run.summary());
        assert!(!out.exists());
    }
    // Perfect sampled fit on one side of the diagonal cannot establish the
    // two-sided contract. Enforce the ordinary proof gate before publishing.
    fs::write(&file, "[[0,0],[1,0],[2,1],[255,128]]").unwrap();
    let run = learn(
        &pkg,
        &[&args[..], &["--architecture", "affine"]].concat(),
        &out,
    );
    assert_eq!(run.code, 1, "{}", run.summary());
    assert!(!out.exists());
    fs::write(
        &file,
        "[[0,0],[1,0],[2,1],[255,128],[128,255],[0,255],[128,128],[255,255],[17,71],[3,1]]",
    )
    .unwrap();
    success(learn(
        &pkg,
        &[&args[..], &["--architecture", "relu"]].concat(),
        &out,
    ));
    let info = report(&out, "contrast::distance", "contrast::preview");
    assert_eq!(info["validation"]["sampling"], "provided");
    assert_eq!(info["validation"]["exhaustive"], false);
    assert_eq!(info["validation"]["exact"], 10);
}

#[test]
fn sampled_structured_output_restores_signed_array_and_boolean_fields() {
    let tmp = Dir::new("learn-record");
    let pkg = fixture(&tmp);
    fs::write(pkg.join("src/tone.spec.mkt"),r#"#[derive(Copy)]
pub struct Pair {
    pub coords: [i8; 2],
    pub active: bool,
}

pub fn original(p: &Pair) -> Pair
    ensures result.coords[0] == p.coords[1]
    ensures result.coords[1] == p.coords[0]
    ensures result.active == p.active;

pub fn fast(p: &Pair) -> Pair
    ensures result.coords[0] == p.coords[1]
    ensures result.coords[1] == p.coords[0]
    ensures result.active == p.active;

example original(Pair { coords: [2, 4], active: true }) admits Pair { coords: [4, 2], active: true };
example original(Pair { coords: [2, 4], active: false }) forbids Pair { coords: [2, 4], active: false };
example fast(Pair { coords: [2, 4], active: true }) admits Pair { coords: [4, 2], active: true };
example fast(Pair { coords: [2, 4], active: false }) forbids Pair { coords: [2, 4], active: false };
"#).unwrap();
    fs::write(
        pkg.join("src/tone.mkt"),
        r#"pub fn original(p: &Pair) -> Pair {
    Pair { coords: [p.coords[1], p.coords[0]], active: p.active }
}

pub fn fast(p: &Pair) -> Pair {
    original(&p)
}
"#,
    )
    .unwrap();
    let args = [
        "--item",
        "tone::original",
        "--as",
        "tone::fast",
        "--max-error",
        "0",
    ];
    let out = tmp.path().join("record");
    let too_large = learn(&pkg, &args, &out);
    assert!(too_large.has_error("K0603"), "{}", too_large.summary());
    assert!(!out.exists());
    let sampled = [&args[..], &["--samples", "128", "--optimize", "size"]].concat();
    success(learn(&pkg, &sampled, &out));
    let info = report(&out, "tone::original", "tone::fast");
    assert_eq!(info["model"]["family"], "product");
    assert_eq!(info["model"]["outputs"].as_array().unwrap().len(), 3);
    assert_eq!(info["optimize"], "size");
    assert_eq!(info["validation"]["sampling"], "generated");
    assert_eq!(info["validation"]["exhaustive"], false);
    assert_eq!(info["validation"]["exact"], 128);
    let repeat = tmp.path().join("again");
    success(learn(&pkg, &sampled, &repeat));
    same_file(&out, &repeat, "learn.json");
    same_file(&out, &repeat, "src/tone.mkt");
    success(kamotsu(&out, &["test"]));
}

#[test]
fn accuracy_search_recovers_exact_rounding_while_static_latency_prefers_a_shift() {
    let tmp = Dir::new("learn-objective");
    let pkg = fixture(&tmp);
    for (goal, divisor, error) in [("accuracy", 257, 0), ("latency", 256, 1)] {
        let out = tmp.path().join(goal);
        success(learn(
            &pkg,
            &[
                TONE,
                &[
                    "--architecture",
                    "auto",
                    "--optimize",
                    goal,
                    "--selection",
                    "static",
                ],
            ]
            .concat(),
            &out,
        ));
        let info = report(&out, "tone::exact", "tone::preview");
        assert_eq!(info["selection"], "static");
        assert!(info["attempts"][0].get("native").is_none());
        assert_eq!(info["model"]["divisor"], divisor);
        assert_eq!(info["validation"]["max_error"], error);
        assert_eq!(info["attempts"][0]["accepted"], true);
    }
}
