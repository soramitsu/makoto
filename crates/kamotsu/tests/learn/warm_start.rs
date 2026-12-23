use super::{copy_package, edit, kamotsu, learn, repo, report, same_file, success, Dir};
use makoto_core::{FnId, IntTy, QName};
use makoto_interp::{Interpreter, Outcome, Value};
use std::fs;

const FLAGS: &[&str] = &["--warm-start", "--item", "x::y", "--selection", "static"];

#[test]
fn learns_a_start_and_measures_complete_searches_on_separate_rows() {
    let tmp = Dir::new("warm");
    let pkg = tmp.path();
    let original = repo().join("examples/learn-warm-start");
    copy_package(&original, pkg);
    let out = pkg.join("trained");
    let run = learn(
        pkg,
        &[FLAGS, &["--samples", "64", "--architecture", "affine"]].concat(),
        &out,
    );
    let record = run.record("learn").cloned();
    success(run);
    let info = report(&out, "x::y", "x::y_learned");
    assert_eq!(record.unwrap()["report"], info);
    assert_eq!(info["generated_target"]["contract"], "teacher");
    assert_eq!(info["proof"]["assumptions"], 0);
    assert_eq!(info["optimize"], "time-to-target");
    assert_eq!(info["model"]["family"], "warm-start");
    assert_eq!(info["model"]["target"], "target");
    assert_eq!(info["model"]["seed"]["family"], "affine");
    let validation = &info["validation"];
    assert_eq!(validation["inputs"], 64);
    assert_eq!(validation["seed"]["inputs"], 51);
    let rows = validation["selection_rows"].as_array().unwrap();
    assert_eq!(rows.len(), 13);
    let cost = |key: &str| rows.iter().map(|r| r[key].as_u64().unwrap()).sum::<u64>();
    assert_eq!(validation["teacher_steps"], cost("teacher_steps"));
    assert_eq!(validation["candidate_steps"], cost("candidate_steps"));
    assert!(cost("candidate_steps") < cost("teacher_steps"));
    let attempts = info["attempts"].as_array().unwrap();
    assert!(attempts.len() > 1);
    let best = attempts
        .iter()
        .filter_map(|a| a["candidate_steps"].as_u64())
        .min();
    assert_eq!(best, Some(cost("candidate_steps")));
    for file in ["Kamotsu.toml", "src/x.mkt", "src/x.spec.mkt"] {
        same_file(&original, pkg, file);
    }
    let source = fs::read_to_string(out.join("src/x.mkt")).unwrap();
    assert_eq!(
        source.matches("while objective(input, candidate)").count(),
        2
    );
    assert!(source.contains("y_learned_seed(input, target)"));
    let spec = fs::read_to_string(out.join("src/x.spec.mkt")).unwrap();
    assert_eq!(spec.matches("ensures input - result <= target").count(), 2);

    // The trained library has no dependency on the report or learner.
    fs::remove_file(out.join("learn.json")).unwrap();
    success(kamotsu(&out, &["test"]));
    let package = kamotsu::load(&out).unwrap();
    let p = package.program();
    let id = FnId(
        p.fns
            .iter()
            .position(|f| f.name == QName::new("x", "y_learned"))
            .unwrap() as u32,
    );
    let interp = Interpreter::new(p).unwrap();
    for input in [0, 1, 157, 255] {
        for target in [0, 1, 7, 123, 255] {
            let args = [input, target].map(|x| Value::int(x, IntTy::U8));
            let run = interp
                .run_function(id, &args, &[], &mut std::io::sink())
                .unwrap();
            assert!(run.contracts_ok());
            let Outcome::Returned(Value::Int(candidate, IntTy::U8)) = run.outcome else {
                panic!()
            };
            assert!(input - candidate <= target);
        }
    }
}

#[test]
fn a_bad_guess_cannot_bypass_a_bound_even_when_all_training_rows_allow_it() {
    let tmp = Dir::new("bounded-warm");
    let pkg = tmp.path();
    copy_package(&repo().join("examples/learn-warm-start"), pkg);
    let file = pkg.join("src/x.mkt");
    edit(
        &file,
        "objective(input, candidate) > (target as i16)",
        "input - candidate > target",
    );
    edit(
        &file,
        "invariant candidate <= 255",
        "invariant candidate <= input",
    );
    edit(
        &file,
        "candidate < 254 && candidate % 5 == input % 5",
        "candidate + 1 < input",
    );
    edit(
        &pkg.join("src/x.spec.mkt"),
        "ensures input",
        "ensures result <= input\n    ensures input",
    );
    let out = pkg.join("bounded");
    fs::write(
        pkg.join("cases.json"),
        "[[250,0],[250,1],[250,2],[250,3],[250,4],[250,5]]",
    )
    .unwrap();
    let args = [
        "--as",
        "x::fast",
        "--architecture",
        "constant",
        "--inputs",
        "cases.json",
        "--probes",
        "5",
    ];
    success(learn(pkg, &[FLAGS, &args].concat(), &out));
    let info = report(&out, "x::y", "x::fast");
    assert_eq!(info["validation"]["probes"]["pool_size"], 6);
    assert_eq!(info["validation"]["inputs"], 5);
    assert_eq!(info["attempts"][0]["accepted"], false);
    assert_ne!(info["model"]["strategy"], "direct");
    assert!(fs::read_to_string(out.join("src/x.mkt"))
        .unwrap()
        .contains("if candidate > input"));
    success(kamotsu(&out, &["test"]));
}

#[test]
fn no_speedup_or_unsupported_search_publishes_nothing() {
    let tmp = Dir::new("warm-refuse");
    let pkg = tmp.path();
    copy_package(&repo().join("examples/learn-warm-start"), pkg);
    let out = pkg.join("unused");
    fs::write(pkg.join("easy.json"), "[[0,0],[2,2],[3,255],[1,9]]").unwrap();
    let args = ["--architecture", "constant", "--inputs", "easy.json"];
    let run = learn(pkg, &[FLAGS, &args].concat(), &out);
    assert_eq!(run.code, 1, "{}", run.summary());
    assert!(
        run.summary().contains("no verified warm start improved"),
        "{}",
        run.summary()
    );
    assert!(!out.exists());

    let original = repo().join("examples/learn-general");
    let run = learn(
        &original,
        &["--item", "calibration::corrected", "--warm-start"],
        &out,
    );
    assert_eq!(run.code, 1, "{}", run.summary());
    assert!(
        run.summary().contains("warm start expects"),
        "{}",
        run.summary()
    );
    assert!(!out.exists());
}

#[cfg(any(target_os = "macos", target_os = "linux"))]
#[test]
fn native_times_each_input_with_the_real_loop_and_checks_both_outputs() {
    let tmp = Dir::new("warm-native");
    let pkg = tmp.path();
    copy_package(&repo().join("examples/learn-warm-start"), pkg);
    let out = pkg.join("trained");
    // These cases all need many updates from zero. A single constant is a
    // good seed, but usually differs from the teacher's stopping point.
    let rows: Vec<_> = (0..20).map(|x| [254, x]).collect();
    fs::write(pkg.join("hard.json"), serde_json::to_vec(&rows).unwrap()).unwrap();
    success(learn(
        pkg,
        &[
            "--item",
            "x::y",
            "--warm-start",
            "--architecture",
            "constant",
            "--inputs",
            "hard.json",
        ],
        &out,
    ));
    let info = report(&out, "x::y", "x::y_learned");
    let best = info["selected_attempt"].as_u64().unwrap() as usize;
    let time = &info["attempts"][best]["native"];
    assert_eq!(time["measurement"], "mean-of-input-medians");
    let selected = info["validation"]["selection_rows"].as_array().unwrap();
    assert_eq!(selected.len(), 4);
    for key in ["teacher_ns", "candidate_ns"] {
        let total = selected
            .iter()
            .map(|row| row["native"][key].as_f64().unwrap())
            .sum::<f64>();
        assert!(total > 0.0);
        assert!((time[key].as_f64().unwrap() - total / 4.0).abs() < 0.0001);
    }
    assert!(time["speedup"].as_f64().unwrap() > 1.0);
}
