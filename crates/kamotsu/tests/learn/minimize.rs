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
    assert_eq!(
        report["model"]["observations"].as_array().unwrap().len() as u64,
        report["evaluations"].as_u64().unwrap()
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
    assert_eq!(signed["model"]["family"], "big-lines-v1");
    assert_eq!(signed["model"]["observations"][0]["value"], "0");
    assert_eq!(signed["best"]["input"], json!(["-1"]));
    assert_eq!(signed["best"]["value"], "-2");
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
    assert_eq!(run["model"]["family"], "big-pool-v1");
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
