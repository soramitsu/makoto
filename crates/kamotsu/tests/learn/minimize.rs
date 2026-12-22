use super::{copy_package, edit, kamotsu, repo, same_file, Dir, Path, Value};
use serde_json::json;
use std::fs;

fn search(pkg: &Path, item: &str, extra: &[&str], status: i32) -> Value {
    let run = kamotsu(
        pkg,
        &[&["learn", "--minimize", "--item", item], extra].concat(),
    );
    assert_eq!(run.code, status, "{}\n{}", run.summary(), run.stderr);
    let report = run.record("learn").unwrap()["report"].clone();
    assert_eq!(report["schema"], "makoto.learn.minimize.v1");
    assert_eq!(report["item"], item);
    let saved = report["resumed"]["observations"].as_u64().unwrap_or(0);
    assert_eq!(
        report["model"]["observations"].as_array().unwrap().len() as u64,
        report["evaluations"].as_u64().unwrap() + saved
    );
    report
}

#[test]
fn full_width_minimum_is_measured_without_editing_or_emitting_a_package() {
    let tmp = Dir::new("minimize-wide");
    let source = repo().join("examples/learn-minimize");
    let pkg = tmp.path();
    copy_package(&source, pkg);
    let item = "calibration::level";
    let pass = search(pkg, item, &["--at-most", "0"], 0);
    let pivot = 245003304183075693693629717350873112248u128;
    assert_eq!(pass["best"]["input"], json!([pivot.to_string()]));
    assert_eq!(pass["best"]["value"], "0");
    assert_eq!(pass["target_met"], true);
    assert_eq!(pass["stop"], "target");
    assert_eq!(pass["evaluations"], 4);
    for row in pass["model"]["observations"].as_array().unwrap() {
        let x = row["input"][0].as_str().unwrap().parse::<u128>().unwrap();
        assert_eq!(row["value"], x.abs_diff(pivot).to_string());
    }
    let miss = search(
        pkg,
        item,
        &[
            "--probes",
            "3",
            "--at-most",
            "0",
            "--expect-review",
            pass["review_digest"].as_str().unwrap(),
        ],
        1,
    );
    assert_eq!(miss["target_met"], false);
    assert_eq!(miss["best"]["input"], json!([(1u128 << 127).to_string()]));
    assert_eq!(miss["stop"], "budget");
    assert_eq!(
        miss["model"]["observations"].as_array().unwrap(),
        &pass["model"]["observations"].as_array().unwrap()[..3]
    );
    let aligned = search(pkg, "calibration::alignment", &["--at-most", "0"], 0);
    assert_eq!(aligned["best"]["input"], json!(["-7301", "12803"]));
    for file in [
        "Kamotsu.toml",
        "src/calibration.mkt",
        "src/calibration.spec.mkt",
    ] {
        same_file(&source, pkg, file);
    }
    for file in ["Kamotsu.lock", "learn.json", "target/learn"] {
        assert!(!pkg.join(file).exists());
    }

    // Even one unrelated unproved assertion must keep the search from running.
    edit(
        &pkg.join("src/calibration.mkt"),
        "assert center == 0;",
        "assert center == 1;",
    );
    let refused = kamotsu(pkg, &["learn", "--item", item, "--minimize"]);
    assert_eq!(refused.code, 1, "{}", refused.summary());
    assert!(refused.record("learn").is_none());
}

#[test]
fn signed_thresholds_and_costs_use_the_declared_return_type() {
    let tmp = Dir::new("minimize-signed");
    let pkg = tmp.path();
    copy_package(&repo().join("examples/learn-minimize"), pkg);
    fs::write(
        pkg.join("src/calibration.mkt"),
        "pub fn loss(x: i128) -> i128 { x }\n",
    )
    .unwrap();
    fs::write(pkg.join("src/calibration.spec.mkt"),
        "pub fn loss(x: i128) -> i128 ensures result == x;\nexample loss(1) admits 1;\nexample loss(0) forbids 1;\n").unwrap();
    let min = i128::MIN.to_string();
    let run = search(pkg, "calibration::loss", &["--at-most", &min], 0);
    assert_eq!(run["best"]["value"], min);
    assert_eq!(run["best"]["input"], json!([min]));
    assert_eq!(run["evaluations"], 2);
    assert_eq!(run["model"]["observations"][0]["value"], "0");
    let run = search(pkg, "calibration::loss", &[], 0);
    assert_eq!(run["stop"], "type-minimum");
    assert!(run["target_met"].is_null());
}

#[test]
fn supplied_rows_use_original_indices_and_validate_even_unqueried_inputs() {
    let tmp = Dir::new("minimize-pool");
    let pkg = repo().join("examples/learn-minimize");
    let path = tmp.path().join("inputs.json");
    let options = ["--inputs", path.to_str().unwrap()];
    let item = "calibration::level";
    fs::write(&path, format!(r#"[["{}"],[2],[3]]"#, u128::MAX)).unwrap();
    let run = search(&pkg, item, &options, 0);
    assert_eq!(run["best"]["index"], 0);
    assert_eq!(run["best"]["input"], json!([u128::MAX.to_string()]));
    assert_eq!(run["stop"], "exhausted");
    assert_eq!(run["evaluations"], 3);

    fs::write(&path, r#"[[0],["0"]]"#).unwrap();
    let duplicate = kamotsu(
        &pkg,
        &[
            "learn",
            "--item",
            item,
            "--minimize",
            "--inputs",
            options[1],
        ],
    );
    assert_eq!(duplicate.code, 1);
    assert!(duplicate.record("learn").is_none());

    fs::write(&path, "[[0],[-1]]").unwrap();
    let refused = kamotsu(
        &pkg,
        &[
            "learn",
            "--item",
            item,
            "--minimize",
            "--probes",
            "1",
            "--inputs",
            options[1],
        ],
    );
    assert_eq!(refused.code, 1);
    assert!(refused.record("learn").is_none());

    fs::write(&path, "[[255, 230],[0],[1,1,1]]").unwrap();
    let run = search(
        &repo().join("examples/learn-shapes"),
        "samples::energy",
        &options,
        0,
    );
    assert_eq!(run["domain"]["kind"], "sequence");
    assert_eq!(run["best"]["index"], 1);
    assert_eq!(run["best"]["value"], "2");
    let run = search(
        &repo().join("examples/learn-general"),
        "meter::score",
        &["--at-most", "7"],
        0,
    );
    assert_eq!(run["best"]["input"], json!(["0", "0"]));
    assert_eq!(run["evaluations"], 2);
}

#[test]
fn synthesis_flags_invalid_limits_and_wrong_objectives_fail_closed() {
    let pkg = repo().join("examples/learn-minimize");
    let prefix = &["learn", "--item", "calibration::level", "--minimize"][..];
    for tail in [
        "--as foo::bar",
        "--out result",
        "--max-error 0",
        "--keys file",
        "--samples 8",
        "--probes 0",
        "--probes 1025",
        "--probes 4 --probes 8",
        "--at-most 2.5",
        "--at-most 0 --at-most 0",
        "--save a.json --save b.json",
        "--resume",
        "--guide level",
        "--minimize",
        "--optimize latency",
        "--architecture auto",
    ] {
        let flags = [prefix, &tail.split_whitespace().collect::<Vec<_>>()].concat();
        assert_eq!(kamotsu(&pkg, &flags).code, 2, "{tail}");
    }
    let bad = kamotsu(&pkg, &[prefix, &["--at-most", "-1"]].concat());
    assert_eq!(bad.code, 1);
    assert!(bad.record("learn").is_none());
    let bad = kamotsu(
        &repo().join("examples/learn"),
        &["learn", "--item", "search::binary_search", "--minimize"],
    );
    assert_eq!(bad.code, 1);
    assert!(bad.record("learn").is_none());
}

#[test]
fn bounds_pin_context_and_allow_arbitrary_full_width_intervals() {
    let pkg = repo().join("examples/learn-minimize");
    let item = "calibration::alignment";
    let run = search(
        &pkg,
        item,
        &[
            "--bounds",
            "[[-7000,-7000],[12000,15000]]",
            "--at-most",
            "301",
        ],
        0,
    );
    assert_eq!(run["best"]["input"], json!(["-7000", "12803"]));
    assert_eq!(run["best"]["value"], "301");
    let bounds = format!(r#"[[ "{}", "{}" ]]"#, u128::MAX - 1, u128::MAX);
    let run = search(&pkg, "calibration::level", &["--bounds", &bounds], 0);
    assert_eq!(run["best"]["input"], json!([(u128::MAX - 1).to_string()]));
    assert_eq!(run["evaluations"], 2);
    for bounds in ["[[0,1]]", "[[3,1],[0,1]]", "[[0,65536],[0,1]]"] {
        let run = kamotsu(
            &pkg,
            &["learn", "--item", item, "--minimize", "--bounds", bounds],
        );
        assert_eq!(run.code, 1);
        assert!(run.record("learn").is_none());
    }
}

fn big_objectives(tmp: &Dir) -> &Path {
    let pkg = tmp.path();
    copy_package(&repo().join("examples/learn-minimize"), pkg);
    fs::write(
        pkg.join("src/calibration.mkt"),
        r#"pub fn units(x: BigUint) -> BigUint { x }
pub fn twice(x: BigInt) -> BigInt { x + x }
"#,
    )
    .unwrap();
    fs::write(
        pkg.join("src/calibration.spec.mkt"),
        r#"pub fn units(x: BigUint) -> BigUint
    ensures result == x;

pub fn twice(x: BigInt) -> BigInt
    ensures result == x + x;

example units(7) admits 7;
example units(8) forbids 7;
example twice(-3) admits -6;
example twice(0) forbids 1;
"#,
    )
    .unwrap();
    pkg
}

#[test]
fn open_search_finds_distant_minima_with_exact_large_costs() {
    let pkg = repo().join("examples/learn-bigint");
    let center = "1606938044258990275541962092341162602522202993782792835301393";
    let floor = "340282366920938463463374607431768211463";
    for (item, x, target) in [
        ("cost::distance", center.to_owned(), "0"),
        ("cost::loss", format!("-{center}"), floor),
    ] {
        let run = search(&pkg, item, &["--probes", "32", "--at-most", target], 0);
        assert_eq!(run["best"]["input"], json!([x]));
        assert_eq!(run["best"]["value"], target);
        assert_eq!(run["stop"], "target");
        assert!(run["evaluations"].as_u64().unwrap() <= 32);
    }
}

#[test]
fn big_defaults_distinguish_zero_from_a_type_minimum() {
    let tmp = Dir::new("minimize-big-defaults");
    let pkg = big_objectives(&tmp);
    let unsigned = search(pkg, "calibration::units", &[], 0);
    assert_eq!(unsigned["domain"]["min"], json!(["0"]));
    assert_eq!(unsigned["domain"]["max"], json!([null]));
    assert_eq!(unsigned["stop"], "type-minimum");
    assert_eq!(unsigned["best"]["value"], "0");
    let signed = search(pkg, "calibration::twice", &["--at-most", "-2"], 0);
    assert_eq!(signed["domain"]["min"], json!([null]));
    assert_eq!(signed["domain"]["max"], json!([null]));
    assert_eq!(signed["model"]["family"], "big-models-v2");
    assert_eq!(signed["model"]["observations"][0]["value"], "0");
    // The slope between the first two calls reaches below the threshold.
    assert_eq!(signed["best"]["input"], json!(["-2"]));
    assert_eq!(signed["best"]["value"], "-4");
    assert_eq!(signed["evaluations"], 3);
    assert_eq!(signed["stop"], "target");
}

#[test]
fn big_bounds_pool_and_thresholds_preserve_low_bits_and_sign() {
    let tmp = Dir::new("minimize-big-precision");
    let pkg = big_objectives(&tmp);
    let x = num_bigint::BigInt::from(1u8) << 257usize;
    let lo = x.to_string();
    let hi = (&x + 1u8).to_string();
    let bounds = json!([[lo, hi]]).to_string();
    let run = search(
        pkg,
        "calibration::units",
        &["--bounds", &bounds, "--at-most", &lo],
        0,
    );
    assert_eq!(run["domain"]["min"], json!([lo]));
    assert_eq!(run["domain"]["max"], json!([hi]));
    assert_eq!(run["model"]["spans"], json!(["1"]));
    assert_eq!(run["best"]["input"], json!([lo]));
    assert_eq!(run["best"]["value"], lo);
    assert_eq!(run["stop"], "target");

    let path = pkg.join("pool.json");
    let rows = json!([[lo], [format!("-{lo}")], [format!("-{hi}")]]);
    fs::write(&path, rows.to_string()).unwrap();
    let cost = ((-&x - 1u8) * 2u8).to_string();
    let run = search(
        pkg,
        "calibration::twice",
        &["--inputs", path.to_str().unwrap(), "--at-most", &cost],
        0,
    );
    assert_eq!(run["model"]["family"], "big-pool-v2");
    assert_eq!(run["best"]["index"], 2);
    assert_eq!(run["best"]["input"], rows[2]);
    assert_eq!(run["best"]["value"], cost);
    assert_eq!(run["stop"], "target");
}

#[test]
fn big_search_rejects_lossy_or_out_of_domain_values_before_querying() {
    let tmp = Dir::new("minimize-big-invalid");
    let pkg = big_objectives(&tmp);
    let prefix = &["learn", "--item", "calibration::units", "--minimize"][..];
    for (flag, value, code) in [
        ("--at-most", "-1", 1),
        ("--at-most", "3.5", 2),
        ("--at-most", "1_000", 2),
        ("--bounds", "[[-1, 2]]", 1),
        ("--bounds", r#"[["-1", null]]"#, 1),
        ("--bounds", r#"[["1.5", "2"]]"#, 1),
        ("--bounds", "[[1.0, 2]]", 1),
        ("--bounds", "[[2, 1]]", 1),
    ] {
        let run = kamotsu(pkg, &[prefix, &[flag, value]].concat());
        assert_eq!(run.code, code, "{flag} {value}: {}", run.summary());
        assert!(run.record("learn").is_none());
    }
    let path = pkg.join("pool.json");
    let args = [
        prefix,
        &["--probes", "1", "--inputs", path.to_str().unwrap()],
    ]
    .concat();
    for rows in [
        r#"[[0], ["-1"]]"#,
        r#"[[0], ["1.5"]]"#,
        "[[0], [1.5]]",
        r#"[[0], ["0"]]"#,
    ] {
        fs::write(&path, rows).unwrap();
        let run = kamotsu(pkg, &args);
        assert_eq!(run.code, 1, "{rows}: {}", run.summary());
        assert!(run.record("learn").is_none());
    }
}

fn trace(path: &Path) -> Value {
    let trace: Value = serde_json::from_slice(&fs::read(path).unwrap()).unwrap();
    assert_eq!(trace["schema"], "makoto.learn.observations.v1");
    trace
}

fn refused(pkg: &Path, args: &[&str], reason: &str) {
    let run = kamotsu(pkg, &[&["learn"], args].concat());
    assert_eq!(run.code, 1, "{reason}: {}", run.summary());
    assert!(run.record("learn").is_none());
    assert!(
        run.summary().contains(reason),
        "{reason}: {}",
        run.summary()
    );
}

#[test]
fn a_saved_search_continues_the_uninterrupted_sequence() {
    let tmp = Dir::new("minimize-resume");
    let file = |name: &str| tmp.path().join(name).to_str().unwrap().to_owned();
    let whole = file("whole.json");
    let part = file("part.json");
    for (example, item, extra) in [
        ("learn-bigint", "cost::loss", &[][..]),
        (
            "learn-bigint",
            "cost::distance",
            &["--bounds", "[[7,99999]]"],
        ),
        // Machine integers use the same search with these flags.
        (
            "learn-minimize",
            "calibration::alignment",
            &["--bounds", "[[0,null],[null,0]]"],
        ),
    ] {
        for old in [&whole, &part] {
            let _ = fs::remove_file(old);
        }
        let pkg = repo().join("examples").join(example);
        let go = |flags: &[&str]| search(&pkg, item, &[extra, flags].concat(), 0);
        let full = go(&["--probes", "12", "--save", &whole]);
        assert!(full["resumed"].is_null() && full["guide"].is_null());
        let first = go(&["--probes", "3", "--save", &part]);
        assert_eq!(first["evaluations"], 3);
        assert_eq!(
            trace(Path::new(&part))["observations"]
                .as_array()
                .unwrap()
                .len(),
            3
        );
        // The saved domain is the default for the rest.
        let rest = search(
            &pkg,
            item,
            &["--probes", "9", "--resume", &part, "--save", &part],
            0,
        );
        assert_eq!(rest["evaluations"], 9);
        assert_eq!(rest["budget"], 9);
        assert_eq!(rest["domain"], full["domain"]);
        assert_eq!(rest["best"], full["best"]);
        assert_eq!(
            rest["resumed"],
            json!({"observations": 3, "outside_domain": 0, "rechecks": 1})
        );
        assert_eq!(rest["model"], full["model"]);
        assert_eq!(fs::read(&part).unwrap(), fs::read(&whole).unwrap());

        // A saved result can answer a new threshold without another search.
        let target = full["best"]["value"].as_str().unwrap();
        let before = fs::read(&part).unwrap();
        let again = go(&["--resume", &part, "--at-most", target]);
        assert_eq!(again["evaluations"], 0);
        assert_eq!(again["stop"], "target");
        assert_eq!(fs::read(&part).unwrap(), before);
        // Nothing may overwrite a file by accident.
        refused(
            &pkg,
            &["--item", item, "--minimize", "--save", &part],
            "already exists",
        );
    }

    // Inspection needs neither a package nor another call.
    let run = kamotsu(tmp.path(), &["learn", "--inspect", &part]);
    assert_eq!(run.code, 0, "{}", run.summary());
    let report = &run.record("learn").unwrap()["report"];
    let saved = trace(Path::new(&part));
    assert_eq!(report["observations"], saved["observations"]);
    assert_eq!(report["evaluations"], 12);
    let best = report["best"]["evaluation"].as_u64().unwrap() as usize;
    assert_eq!(
        report["best"]["value"],
        saved["observations"][best]["value"]
    );
    assert_eq!(kamotsu(tmp.path(), &["learn", "--inspect"]).code, 2);
}

#[test]
fn new_bounds_keep_only_the_saved_measurements_inside() {
    let tmp = Dir::new("minimize-rebound");
    let path = tmp.path().join("run.json");
    let file = path.to_str().unwrap();
    let pkg = repo().join("examples/learn-bigint");
    let first = search(&pkg, "cost::loss", &["--probes", "10", "--save", file], 0);
    let positive = |x: &Value| !x["input"][0].as_str().unwrap().starts_with('-');
    let rows = first["model"]["observations"].as_array().unwrap();
    let kept = rows.iter().filter(|x| positive(x)).count();
    assert!(0 < kept && kept < 10);
    let flags = [
        "--resume", file, "--save", file, "--probes", "4", "--bounds",
    ];
    let open = [&flags[..], &["[[0,null]]"]].concat();
    let next = search(&pkg, "cost::loss", &open, 0);
    assert_eq!(next["resumed"]["observations"], kept);
    assert_eq!(next["resumed"]["outside_domain"], 10 - kept);
    assert!(next["model"]["observations"]
        .as_array()
        .unwrap()
        .iter()
        .all(positive));
    // Widening the domain again recovers all of them.
    let saved = trace(&path);
    assert_eq!(saved["outside_domain"].as_array().unwrap().len(), 10 - kept);
    let wide = [&flags[..], &["[[null,null]]"]].concat();
    let last = search(&pkg, "cost::loss", &wide, 0);
    assert_eq!(last["resumed"]["observations"], 14);
    assert_eq!(last["best"], first["best"]);
}

#[test]
fn altered_or_mismatched_saves_are_rejected() {
    let tmp = Dir::new("minimize-altered");
    let path = tmp.path().join("run.json");
    let file = path.to_str().unwrap();
    let pkg = repo().join("examples/learn-bigint");
    let item = "cost::loss";
    let resume = [
        "--item",
        item,
        "--minimize",
        "--probes",
        "2",
        "--resume",
        file,
    ];
    search(&pkg, item, &["--probes", "6", "--save", file], 0);
    let good = trace(&path);
    let alter = |reason: &str, change: &dyn Fn(&mut Value)| {
        let mut bad = good.clone();
        change(&mut bad);
        fs::write(&path, bad.to_string()).unwrap();
        refused(&pkg, &resume, reason);
    };
    alter("expected the schema", &|t| t["schema"] = json!("v0"));
    alter("unknown field", &|t| t["note"] = json!(1));
    alter("the saved search measured cost::other", &|t| {
        t["item"] = json!("cost::other")
    });
    alter("has changed", &|t| t["teacher_model"] = json!("sha256:00"));
    alter("signature", &|t| t["input_types"] = json!(["BigUint"]));
    alter("signature", &|t| t["output_type"] = json!("BigUint"));
    alter("invalid `domain`", &|t| t["domain"]["min"] = json!(["1.5"]));
    alter("invalid `domain`", &|t| t["domain"]["max"] = json!([]));
    alter("outside the saved domain", &|t| {
        t["domain"]["min"] = json!(["1"])
    });
    alter("already measured", &|t| {
        t["observations"][3] = t["observations"][1].clone()
    });
    alter("expected 1 coordinates", &|t| {
        t["observations"][0]["input"] = json!(["0", "0"])
    });
    alter("inside the saved domain", &|t| {
        t["outside_domain"] = json!([{"input": ["5"], "value": "5"}]);
    });
    for value in [
        json!(3),
        json!("1.0"),
        json!("+1"),
        json!("1_0"),
        json!(null),
    ] {
        alter("plain decimal", &|t| {
            t["observations"][2]["value"] = value.clone()
        });
        alter("plain decimal", &|t| {
            t["observations"][2]["input"] = json!([value])
        });
    }
    alter("kind of domain", &|t| {
        t["observations"][0]["index"] = json!(0)
    });
    // A lower value than the objective returns cannot become the result.
    alter("for the best saved input", &|t| {
        t["observations"][4]["value"] = json!("-1")
    });
    for text in ["", "[]", "{}", &good.to_string()[..90]] {
        fs::write(&path, text).unwrap();
        refused(&pkg, &resume, "cannot resume");
        refused(&pkg, &["--inspect", file], "run.json");
    }
    fs::write(&path, good.to_string()).unwrap();
    let other = [&["--item", "cost::distance"], &resume[2..]].concat();
    refused(&pkg, &other, "the saved search measured cost::loss");
    let absent = [&resume[..6], &["missing.json"]].concat();
    refused(&pkg, &absent, "cannot read missing.json");
    let nowhere = ["--save", "missing/run.json"];
    refused(&pkg, &[&resume[..], &nowhere].concat(), "cannot save");
}

#[test]
fn saved_candidate_lists_need_the_same_candidates() {
    let tmp = Dir::new("minimize-resume-pool");
    let inputs = tmp.path().join("inputs.json");
    let path = tmp.path().join("run.json");
    let (list, file) = (inputs.to_str().unwrap(), path.to_str().unwrap());
    for (example, item, rows) in [
        (
            "learn-bigint",
            "cost::loss",
            r#"[[4],[-9],["-77777777777777777777777"],[0],[12]]"#,
        ),
        (
            "learn-minimize",
            "calibration::level",
            "[[4],[9],[77],[0],[12]]",
        ),
        (
            "learn-shapes",
            "samples::energy",
            "[[255, 230],[3],[4],[1,1,1],[9,9]]",
        ),
    ] {
        let _ = fs::remove_file(&path);
        let pkg = repo().join("examples").join(example);
        fs::write(&inputs, rows).unwrap();
        let pool = ["--inputs", list, "--probes", "2"];
        let go = |more: &[&str]| search(&pkg, item, &[&pool[..], more].concat(), 0);
        let first = go(&["--save", file]);
        assert_eq!(first["evaluations"], 2);
        let next = go(&["--resume", file, "--save", file]);
        assert_eq!(next["resumed"]["observations"], 2);
        let last = go(&["--resume", file]);
        assert_eq!(last["evaluations"], 1);
        assert_eq!(last["stop"], "exhausted");
        let rows = last["model"]["observations"].as_array().unwrap();
        let mut order: Vec<_> = rows.iter().map(|o| o["index"].as_u64().unwrap()).collect();
        order.sort_unstable();
        assert_eq!(order, [0, 1, 2, 3, 4]);

        let resume = ["--item", item, "--minimize", "--resume", file];
        // Sequences have no other domain.
        let reason = if item == "samples::energy" {
            "unsupported type"
        } else {
            "--inputs"
        };
        refused(&pkg, &resume, reason);
        fs::write(&inputs, "[[4],[9],[78],[0],[12]]").unwrap();
        refused(&pkg, &[&resume[..], &pool].concat(), "--inputs differs");
    }
}

#[test]
fn guides_propose_inputs_but_only_the_objective_is_reported() {
    let tmp = Dir::new("minimize-guide");
    let pkg = tmp.path();
    copy_package(&repo().join("examples/learn-minimize"), pkg);
    fs::write(
        pkg.join("src/calibration.mkt"),
        r#"pub fn cost(x: BigInt, y: BigInt) -> BigInt {
    magnitude(x - CENTER) + 3 * magnitude(x + y) + 1000
}
pub fn near(x: BigInt, y: BigInt) -> BigInt {
    magnitude(x - CENTER - 5) + magnitude(x + y)
}
pub fn magnitude(d: BigInt) -> BigInt { if d < 0 { -d } else { d } }
pub fn away(x: BigInt, y: BigInt) -> BigInt { x + x + y }
pub fn vague(x: BigInt, y: BigInt) -> u8 { if x < y { 1 } else { 2 } }
pub fn alone(x: BigInt) -> BigInt { x }
pub fn direct(x: BigInt, y: BigInt) -> BigInt { cost(x, y) }
"#,
    )
    .unwrap();
    fs::write(
        pkg.join("src/calibration.spec.mkt"),
        r#"pub const CENTER: BigInt = 1606938044258990275541962092341162602522202993782792835301393;

pub fn magnitude(d: BigInt) -> BigInt ensures result >= 0;
pub fn cost(x: BigInt, y: BigInt) -> BigInt ensures result >= 1000;
pub fn near(x: BigInt, y: BigInt) -> BigInt ensures result >= 0;
pub fn away(x: BigInt, y: BigInt) -> BigInt ensures result == x + x + y;
pub fn vague(x: BigInt, y: BigInt) -> u8 ensures result <= 2;
pub fn alone(x: BigInt) -> BigInt ensures result == x;
pub fn direct(x: BigInt, y: BigInt) -> BigInt ensures result >= 1000;

example cost(CENTER, -1606938044258990275541962092341162602522202993782792835301393) admits 1000;
example cost(0, 0) forbids 0;
example near(CENTER, -1606938044258990275541962092341162602522202993782792835301393) admits 5;
example near(0, 0) forbids -1;
example direct(CENTER, -1606938044258990275541962092341162602522202993782792835301393) admits 1000;
example magnitude(-3) admits 3;
example magnitude(3) forbids -3;
example away(1, 2) admits 4;
example away(1, 2) forbids 3;
example vague(0, 0) admits 2;
example vague(0, 0) forbids 3;
example alone(1) admits 1;
example alone(1) forbids 0;
example direct(0, 0) forbids 0;
"#,
    )
    .unwrap();
    let item = "calibration::cost";
    let center = "1606938044258990275541962092341162602522202993782792835301393";
    for name in ["near", "away", "vague"] {
        let guide = format!("calibration::{name}");
        let run = search(
            pkg,
            item,
            &["--guide", &guide, "--at-most", "1000", "--probes", "64"],
            0,
        );
        assert_eq!(run["best"]["input"], json!([center, format!("-{center}")]));
        assert_eq!(run["guide"]["item"], guide);
        let calls = run["guide"]["evaluations"].as_u64().unwrap();
        assert!(calls > 0, "{name}");
        if name == "near" {
            let start = run["guide"]["minimizer"].clone();
            assert_eq!(run["model"]["observations"][1]["input"], start);
            assert!(run["guide"]["improvements"].as_u64().unwrap() > 0);
        }
    }
    let args = ["--item", item, "--minimize", "--guide"];
    for (guide, reason) in [
        ("cost", "evaluates calibration::cost"),
        ("direct", "evaluates calibration::cost"),
        ("alone", "needs the parameters of calibration::cost"),
        ("absent", "unknown function"),
    ] {
        let guide = format!("calibration::{guide}");
        refused(pkg, &[&args[..], &[&guide]].concat(), reason);
    }
}

#[test]
fn an_endless_descent_is_reported_as_evidence() {
    let tmp = Dir::new("minimize-endless");
    let pkg = big_objectives(&tmp);
    let run = search(pkg, "calibration::twice", &["--probes", "24"], 0);
    assert_eq!(run["stop"], "budget");
    assert_eq!(run["evaluations"], 24);
    assert_eq!(run["unbounded_evidence"]["coordinates"], json!([0]));
    assert!(run["unbounded_evidence"]["improvements"].as_u64().unwrap() >= 4);
    // A bound on the falling side removes the reason to suspect one.
    let run = search(
        pkg,
        "calibration::twice",
        &["--probes", "24", "--bounds", "[[-5000,null]]"],
        0,
    );
    assert_eq!(run["best"]["value"], "-10000");
    assert!(run["unbounded_evidence"].is_null());
}
