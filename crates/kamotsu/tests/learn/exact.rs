//! Learn and compare functions whose values exceed every machine integer.
//! Expected results are computed here with `BigInt`, never by the learner.
use super::{kamotsu, learn, repo, success, Dir, Run};
use num_bigint::BigInt;
use serde_json::{json, Value};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn pow2(bits: u32) -> BigInt {
    BigInt::from(2).pow(bits)
}

fn text(n: BigInt) -> String {
    n.to_string()
}

/// Write a 0.2 library with one module named `cost`.
fn package(tmp: &Dir, implementation: &str, spec: &str) -> PathBuf {
    let pkg = tmp.path().join("original");
    fs::create_dir_all(pkg.join("src")).unwrap();
    fs::write(
        pkg.join("Kamotsu.toml"),
        "[package]\nname = \"costs\"\nversion = \"0.1.0\"\nedition = \"2027\"\n\n\
         [toolchain]\nmakoto = \"0.2.0\"\nproof_profile = \"makoto-linear/4\"\n\n\
         [library]\nmodules = [\"cost\"]\n",
    )
    .unwrap();
    fs::write(pkg.join("src/cost.mkt"), implementation).unwrap();
    fs::write(pkg.join("src/cost.spec.mkt"), spec).unwrap();
    pkg
}

fn saved(out: &Path) -> Value {
    let info: Value = serde_json::from_slice(&fs::read(out.join("learn.json")).unwrap()).unwrap();
    assert_eq!(info["schema"], "makoto.learn.exact.v1");
    info
}

/// Learn and return the published report, which must match the JSON record.
fn learned(pkg: &Path, args: &[&str], out: &Path) -> Value {
    let run = learn(pkg, args, out);
    let record = run.record("learn").cloned();
    success(run);
    let info = saved(out);
    assert_eq!(record.unwrap()["report"], info);
    info
}

fn shown(run: &Run) -> String {
    let stdout = String::from_utf8_lossy(&run.stdout);
    format!("{}\n{stdout}\n{}", run.summary(), run.stderr)
}

fn fails(run: Run, code: i32, text: &str) {
    assert_eq!(run.code, code, "{}\n{}", run.summary(), run.stderr);
    let all = shown(&run);
    assert!(all.contains(text), "missing `{text}` in\n{all}");
}

fn exact(part: &Value) {
    assert_eq!(part["exact"], part["inputs"]);
    assert_eq!(part["max_error"], "0");
    assert_eq!(part["total_error"], "0");
}

fn proved(info: &Value) {
    let facts = &info["formally_established"];
    assert_eq!(facts["complete"], true, "{facts}");
    assert_eq!(facts["obligations"], facts["proved"]);
    assert_eq!(facts["open"], json!([]));
    assert!(facts["obligations"].as_u64().unwrap() > 0);
}

fn write_rows(path: &Path, rows: &[Vec<BigInt>]) {
    let text: Vec<Vec<String>> = rows
        .iter()
        .map(|r| r.iter().map(ToString::to_string).collect())
        .collect();
    fs::write(path, serde_json::to_vec(&text).unwrap()).unwrap();
}

/// Compare the saved model with its teacher and return the report.
fn compare(pkg: &Path, names: [&str; 2], model: Option<&Path>, rows: &[Vec<BigInt>]) -> Value {
    let file = pkg.join("target").join("rows.json");
    fs::create_dir_all(file.parent().unwrap()).unwrap();
    write_rows(&file, rows);
    let file = file.to_str().unwrap();
    let mut args = vec!["learn", "--evaluate", "--item", names[0], "--as", names[1]];
    if let Some(dir) = model {
        args.extend(["--model", dir.to_str().unwrap()]);
    }
    args.extend(["--inputs", file]);
    let run = kamotsu(pkg, &args);
    let report = run.record("learn").cloned();
    success(run);
    let report = report.unwrap()["report"].clone();
    assert_eq!(report["schema"], "makoto.learn.evaluate.v1");
    assert_eq!(report["rows"].as_array().unwrap().len(), rows.len());
    report
}

#[test]
fn an_unbounded_affine_function_is_learned_proved_and_evaluated() {
    let tmp = Dir::new("exact-affine");
    let k: BigInt = pow2(900) + 17;
    let b: BigInt = pow2(4096) - 3;
    let pkg = package(
        &tmp,
        &format!("pub fn calculate(x: BigInt) -> BigInt {{ {k} * x - {b} }}\n"),
        &format!(
            "pub fn calculate(x: BigInt) -> BigInt ensures result == {k} * x - {b};\n\
             example calculate(0) admits -{b};\nexample calculate(0) forbids 0;\n"
        ),
    );
    let out = tmp.path().join("learned");
    let info = learned(&pkg, &["--item", "cost::calculate"], &out);
    assert_eq!(info["as"], "cost::calculate_learned");
    assert_eq!(info["max_error"], "0");
    let formula = &info["models"][0]["formula"];
    assert_eq!(formula["terms"][0]["coefficient"], k.to_string());
    assert_eq!(formula["constant"], text(-&b));
    assert_eq!(formula["divisor"], "1");
    let measured = &info["empirical"];
    exact(&measured["training"]);
    exact(&measured["holdout"]);
    assert_eq!(measured["holdout"]["inputs"], 64);
    assert_eq!(measured["exhaustive"], false);
    proved(&info);
    assert_eq!(info["formally_established"]["error_bound"], "0");

    // The saved directory is an ordinary package for a new process.
    success(kamotsu(&out, &["prove"]));
    success(kamotsu(&out, &["test"]));
    success(kamotsu(&out, &["test", "--native"]));
    let rows: Vec<Vec<BigInt>> = [
        pow2(16384) + 5,
        -pow2(9000),
        BigInt::from(-1),
        BigInt::from(0),
    ]
    .into_iter()
    .map(|x| vec![x])
    .collect();
    let names = ["cost::calculate", "cost::calculate_learned"];
    let report = compare(&pkg, names, Some(&out), &rows);
    exact(&report["comparison"]);
    for (x, row) in rows.iter().zip(report["rows"].as_array().unwrap()) {
        let y = text(&k * &x[0] - &b);
        assert_eq!(row["original"], json!([y]));
        assert_eq!(row["learned"], json!([y]));
        assert_eq!(row["signed_error"], json!(["0"]));
    }
    let input = format!("[\"{}\"]", pow2(200));
    let one = ["learn", "--evaluate", "--item", names[1], "--input", &input];
    let run = kamotsu(&out, &one);
    let report = run.record("learn").cloned().unwrap()["report"].clone();
    success(run);
    assert_eq!(
        report["rows"][0]["output"],
        json!([text(&k * pow2(200) - &b)])
    );
    // A second run must not overwrite the result.
    fails(
        learn(&pkg, &["--item", "cost::calculate"], &out),
        1,
        "output must be a new directory",
    );
}

#[test]
fn hidden_boundaries_near_two_to_the_500_are_located_exactly() {
    let tmp = Dir::new("exact-pieces");
    let c: BigInt = pow2(500) + 98765;
    let d = pow2(80);
    let pkg = package(
        &tmp,
        &format!(
            "pub fn distance(x: BigInt) -> BigInt {{ if x >= {c} {{ x - {c} + {d} }} else {{ {c} - x + {d} }} }}\n\
             pub fn jump(x: BigUint) -> BigUint {{ if x < {c} {{ 2 * x }} else {{ 2 * x + {d} }} }}\n"
        ),
        &format!(
            "pub fn distance(x: BigInt) -> BigInt ensures x >= {c} ==> result == x - {c} + {d} ensures x < {c} ==> result == {c} - x + {d};\n\
             example distance({c}) admits {d};\nexample distance({c}) forbids 0;\n\
             pub fn jump(x: BigUint) -> BigUint ensures x < {c} ==> result == 2 * x ensures x >= {c} ==> result == 2 * x + {d};\n\
             example jump(3) admits 6;\nexample jump(3) forbids 0;\n"
        ),
    );
    let rows: Vec<Vec<BigInt>> = (-2..=2).map(|k| vec![&c + k]).collect();
    for name in ["distance", "jump"] {
        let out = tmp.path().join(name);
        let item = format!("cost::{name}");
        let info = learned(&pkg, &["--item", &item], &out);
        assert_eq!(info["models"][0]["family"], "piecewise");
        exact(&info["empirical"]["holdout"]);
        proved(&info);
        let report = compare(&pkg, [&item, &format!("{item}_learned")], Some(&out), &rows);
        exact(&report["comparison"]);
        if name == "jump" {
            // No formula predicts a jump. Only queries can pin it down.
            let cut = &info["models"][0]["formula"]["cut"];
            assert_eq!(cut["limit"], c.to_string());
            assert_eq!(cut["largest_below"], text(&c - 1));
        }
    }
}

#[test]
fn records_arrays_and_mixed_widths_keep_their_layout() {
    let tmp = Dir::new("exact-records");
    let k = pow2(300) + 1;
    let pkg = package(
        &tmp,
        &format!(
            "pub fn step(p: Point, d: [BigInt; 2], w: u64) -> Point {{ Point {{ x: p.x + {k} * d[0], n: p.n + (w as BigUint), far: p.far }} }}\n\
             pub fn pick(b: bool, x: u64, y: i128) -> i128 {{ if b {{ y }} else {{ (x as i128) + 1 }} }}\n"
        ),
        &format!(
            "#[derive(Copy)]\npub struct Point {{ x: BigInt, n: BigUint, far: bool }}\n\
             pub fn step(p: Point, d: [BigInt; 2], w: u64) -> Point ensures result.x == p.x + {k} * d[0] ensures result.n == p.n + w ensures result.far == p.far;\n\
             example step(Point {{ x: 1, n: 2, far: true }}, [0, 4], 5) admits Point {{ x: 1, n: 7, far: true }};\n\
             example step(Point {{ x: 1, n: 2, far: true }}, [0, 4], 5) forbids Point {{ x: 1, n: 7, far: false }};\n\
             pub fn pick(b: bool, x: u64, y: i128) -> i128 ensures b ==> result == y ensures !b ==> result == x + 1;\n\
             example pick(true, 1, 3) admits 3;\nexample pick(true, 1, 3) forbids 2;\n"
        ),
    );
    let out = tmp.path().join("step");
    let info = learned(&pkg, &["--item", "cost::step"], &out);
    assert_eq!(
        info["input_types"],
        json!(["BigInt", "BigUint", "bool", "BigInt", "BigInt", "u64"])
    );
    assert_eq!(info["output_types"], json!(["BigInt", "BigUint", "bool"]));
    exact(&info["empirical"]["holdout"]);
    proved(&info);
    success(kamotsu(&out, &["test", "--native"]));
    let rows = vec![[
        -pow2(2000),
        pow2(700),
        BigInt::from(1),
        pow2(512),
        BigInt::from(9),
        BigInt::from(u64::MAX),
    ]
    .to_vec()];
    let report = compare(
        &pkg,
        ["cost::step", "cost::step_learned"],
        Some(&out),
        &rows,
    );
    let expected = json!([
        text(-pow2(2000) + &k * pow2(512)),
        text(pow2(700) + u64::MAX),
        true
    ]);
    assert_eq!(report["rows"][0]["learned"], expected);
    exact(&report["comparison"]);

    let out = tmp.path().join("pick");
    let info = learned(&pkg, &["--item", "cost::pick"], &out);
    exact(&info["empirical"]["training"]);
    exact(&info["empirical"]["holdout"]);
    proved(&info);
}

#[test]
fn labeled_examples_keep_quoted_and_bare_numbers_exact() {
    let tmp = Dir::new("exact-json");
    let root = tmp.path();
    // Doubles near 2^70 are 2^18 apart. Both spellings must keep the last digit.
    let k: BigInt = pow2(70) + 1;
    let b: BigInt = pow2(512) + 3;
    let f = |x: &BigInt| &k * x - &b;
    let rows: Vec<String> = (0..12u32)
        .map(|i| {
            let x = pow2(66 + 3 * i) + i;
            let y = f(&x);
            if i % 2 == 0 {
                format!("[{x}, {y}]")
            } else {
                format!("{{\"input\": \"{x}\", \"output\": \"{y}\"}}")
            }
        })
        .collect();
    fs::write(root.join("data.json"), format!("[{}]", rows.join(",\n"))).unwrap();
    let out = root.join("learned");
    let info = learned(root, &["--examples", "data.json"], &out);
    assert_eq!(info["as"], "model::predict");
    assert_eq!(info["item"], Value::Null);
    let formula = &info["models"][0]["formula"];
    assert_eq!(formula["terms"][0]["coefficient"], k.to_string());
    assert_eq!(formula["constant"], text(-&b));
    assert_eq!(info["empirical"]["training"]["inputs"], 10);
    assert_eq!(info["empirical"]["holdout"]["inputs"], 2);
    exact(&info["empirical"]["holdout"]);
    proved(&info);
    assert_eq!(info["formally_established"]["error_bound"], Value::Null);
    assert!(!root.join("Kamotsu.toml").exists());

    success(kamotsu(&out, &["prove"]));
    success(kamotsu(&out, &["test", "--native"]));
    success(kamotsu(&out, &["build", "--release", "--unreviewed"]));
    let x = pow2(5000) + 1;
    for input in [format!("[{x}]"), format!("\"{x}\"")] {
        let item = "model::predict";
        let run = kamotsu(
            &out,
            &["learn", "--evaluate", "--item", item, "--input", &input],
        );
        let report = run.record("learn").cloned().unwrap()["report"].clone();
        success(run);
        assert_eq!(report["rows"][0]["output"], json!([f(&x).to_string()]));
    }
}

#[test]
fn an_unnamed_table_needs_no_module_in_the_current_package() {
    let tmp = Dir::new("exact-in-package");
    let pkg = package(
        &tmp,
        "pub fn one(x: u8) -> u8 { x }\n",
        "pub fn one(x: u8) -> u8 ensures result == x;\n\
         example one(1) admits 1;\nexample one(1) forbids 2;\n",
    );
    // Declared 128-bit columns reach both ends of their types.
    let rows: Vec<Value> = [
        u128::MAX,
        0,
        1,
        7,
        1 << 64,
        1 << 90,
        3 << 100,
        12345,
        99,
        1 << 127,
    ]
    .into_iter()
    .zip([
        i128::MIN,
        5,
        -1,
        0,
        i128::MAX,
        1 << 90,
        -9,
        77,
        -(1 << 70),
        2,
    ])
    .map(|(x, y)| {
        let z: BigInt = BigInt::from(x) * 3 - BigInt::from(y);
        json!({"inputs": [x.to_string(), y.to_string()], "output": z.to_string()})
    })
    .collect();
    let table = json!({"input_types": ["u128", "i128"], "examples": rows});
    fs::write(pkg.join("data.json"), table.to_string()).unwrap();
    fs::write(
        pkg.join("small.json"),
        "[[1, 5], [2, 8], [3, 11], [10, 32]]",
    )
    .unwrap();
    let before = fs::read(pkg.join("src/cost.mkt")).unwrap();

    // Exactly as a user types it, with a destination inside the package.
    let args = ["learn", "--examples", "data.json", "--out", "learned"];
    success(kamotsu(&pkg, &args));
    let info = saved(&pkg.join("learned"));
    assert_eq!(info["as"], "model::predict");
    assert_eq!(info["input_types"], json!(["u128", "i128"]));
    exact(&info["empirical"]["training"]);
    exact(&info["empirical"]["holdout"]);
    proved(&info);
    let examples = &info["formally_established"]["examples"];
    let failed = examples["not_proved"].as_array().unwrap().len() as u64;
    let [candidates, kept] = ["candidates", "kept"].map(|k| examples[k].as_u64().unwrap());
    assert!(kept >= 2 && kept + failed <= candidates, "{examples}");

    // The 32-bit fitter follows the same rule.
    let args = [
        "learn",
        "--examples",
        "small.json",
        "--out",
        "learned-small",
    ];
    success(kamotsu(&pkg, &args));
    assert!(pkg.join("learned-small/src/model.mkt").exists());
    assert_eq!(fs::read(pkg.join("src/cost.mkt")).unwrap(), before);
    success(kamotsu(&pkg, &["check"]));
    // A named target still has to be in a module of this package.
    let named = [
        "learn",
        "--examples",
        "data.json",
        "--as",
        "model::predict",
        "--out",
        "other",
    ];
    fails(kamotsu(&pkg, &named), 1, "must belong to this package");
}

#[test]
fn unproved_contract_examples_are_named_and_publish_nothing() {
    let tmp = Dir::new("exact-open");
    let root = tmp.path();
    let b: BigInt = pow2(300) + 7;
    let rows: Vec<Value> = (0..12i64)
        .map(|i| {
            let x = pow2(80) * (i * i - 9) + i;
            json!({"input": x.to_string(), "output": [text(&x + &b), text(&x * 3 - &b)]})
        })
        .collect();
    fs::write(root.join("data.json"), json!(rows).to_string()).unwrap();
    let out = root.join("learned");
    let run = learn(root, &["--examples", "data.json"], &out);
    if run.code == 0 {
        // A stronger prover may accept these examples.
        proved(&saved(&out));
        return;
    }
    assert!(!out.exists());
    let message = shown(&run);
    for text in [
        "contract examples do not prove",
        "Open obligations: model::@example",
        "of 11 candidates",
        "Nothing was written",
    ] {
        assert!(message.contains(text), "missing `{text}` in\n{message}");
    }
}

#[test]
fn malformed_tables_publish_nothing() {
    let tmp = Dir::new("exact-malformed");
    let root = tmp.path();
    let big = pow2(80);
    let out = root.join("learned");
    for (data, reason) in [
        (format!("[[{big}.5, 1], [2, 3]]"), "expected"),
        (
            format!("[[\"{big}\", 1.5], [2, 3]]"),
            "not an exact integer",
        ),
        (
            format!("[[\"{big}\", 1e30], [2, 3]]"),
            "not an exact integer",
        ),
        (
            format!("[[\"{big}\", null], [2, 3]]"),
            "expected an integer",
        ),
        (format!("[[\"{big}\", true], [2, 3]]"), "cannot mix"),
        (
            format!("[[\"{big}\", 1], [\"{big}\", 2]]"),
            "conflicting outputs",
        ),
        (format!("[[\"{big}\", 1], [{big}, 1]]"), "duplicate input"),
        (format!("[[\"{big}\", 1], [1, 2, 3]]"), "row 1 needs"),
        (
            format!(
                "{{\"input_types\": [\"u128\"], \"examples\": [[\"{}\", 1]]}}",
                pow2(128)
            ),
            "do not fit u128",
        ),
        (
            format!("{{\"input_types\": [\"BigUint\"], \"examples\": [[\"-{big}\", 1]]}}"),
            "do not fit BigUint",
        ),
        (
            "{\"input_types\": [\"BigInt\", \"f64\"], \"examples\": [[\"1\", 1, 1]]}".into(),
            "unsupported type f64",
        ),
    ] {
        fs::write(root.join("data.json"), &data).unwrap();
        fails(learn(root, &["--examples", "data.json"], &out), 1, reason);
        assert!(!out.exists(), "{data}");
    }
}

#[test]
fn noisy_examples_report_the_reachable_error_before_publishing() {
    let tmp = Dir::new("exact-noise");
    let root = tmp.path();
    let k = pow2(400) + 7;
    let rows: Vec<String> = (0..60i32)
        .map(|i| {
            let x = pow2(100) + 1000 * i;
            let noise = (i * i * 31 + 7 * i) % 23 - 11;
            format!("[\"{x}\", \"{}\"]", &k * &x + noise)
        })
        .collect();
    fs::write(root.join("data.json"), format!("[{}]", rows.join(","))).unwrap();
    let out = root.join("learned");
    let run = learn(root, &["--examples", "data.json"], &out);
    assert_eq!(run.code, 1);
    let message = shown(&run);
    assert!(
        message.contains("reproduces every observation exactly"),
        "{message}"
    );
    assert!(!out.exists());
    // The suggested budget must work as printed.
    let tail = message.split("rerun with --max-error ").nth(1).unwrap();
    let budget: String = tail.chars().take_while(char::is_ascii_digit).collect();
    let limit: i32 = budget.parse().unwrap();
    assert!((1..=13).contains(&limit), "{limit}");
    let info = learned(
        root,
        &["--examples", "data.json", "--max-error", &budget],
        &out,
    );
    assert_eq!(info["max_error"], budget);
    for part in ["training", "holdout"] {
        let error: i32 = info["empirical"][part]["max_error"]
            .as_str()
            .unwrap()
            .parse()
            .unwrap();
        assert!((1..=limit).contains(&error), "{part} {error}");
    }
    assert_eq!(info["formally_established"]["error_bound"], Value::Null);
    proved(&info);
}

#[test]
fn predictions_outside_the_result_type_are_clamped_by_the_contract() {
    let tmp = Dir::new("exact-clamp");
    let root = tmp.path();
    let k = pow2(20);
    let rows: Vec<String> = (0..10)
        .map(|i| format!("[\"{i}\", \"{}\"]", &k * i))
        .collect();
    let table = format!(
        "{{\"input_types\": [\"BigInt\"], \"output_type\": \"u64\", \"examples\": [{}]}}",
        rows.join(",")
    );
    fs::write(root.join("data.json"), table).unwrap();
    let out = root.join("learned");
    let info = learned(
        root,
        &["--examples", "data.json", "--as", "scale::up"],
        &out,
    );
    proved(&info);
    success(kamotsu(&out, &["prove"]));
    let rows = [-pow2(300), pow2(43), pow2(44), pow2(9000)];
    write_rows(&root.join("rows.json"), &rows.map(|x| vec![x]));
    let file = root.join("rows.json");
    let run = kamotsu(
        &out,
        &[
            "learn",
            "--evaluate",
            "--item",
            "scale::up",
            "--inputs",
            file.to_str().unwrap(),
        ],
    );
    let report = run.record("learn").cloned().unwrap()["report"].clone();
    success(run);
    let outputs: Vec<&Value> = report["rows"]
        .as_array()
        .unwrap()
        .iter()
        .map(|r| &r["output"][0])
        .collect();
    let max = u64::MAX.to_string();
    assert_eq!(json!(outputs), json!(["0", pow2(63).to_string(), max, max]));
    let spec = fs::read_to_string(out.join("src/scale.spec.mkt")).unwrap();
    assert!(spec.contains(&max), "{spec}");
}

#[test]
fn preconditions_are_respected_and_failures_are_errors() {
    let tmp = Dir::new("exact-requires");
    let pkg = package(
        &tmp,
        "pub fn half(x: BigUint) -> BigUint { (3 * x - 1) / 2 }\n\
         pub fn residue(x: BigInt) -> BigInt { x % 7 }\n",
        "pub fn half(x: BigUint) -> BigUint requires x > 5 ensures result == (3 * x - 1) / 2;\n\
         example half(7) admits 10;\nexample half(7) forbids 0;\n\
         pub fn residue(x: BigInt) -> BigInt ensures -7 < result && result < 7;\n\
         example residue(1) admits 1;\nexample residue(1) forbids 8;\n",
    );
    let out = tmp.path().join("half");
    let info = learned(&pkg, &["--item", "cost::half"], &out);
    exact(&info["empirical"]["holdout"]);
    assert!(info["empirical"]["precondition_skips"].as_u64().unwrap() > 0);
    proved(&info);
    let spec = fs::read_to_string(out.join("src/cost.spec.mkt")).unwrap();
    assert_eq!(spec.matches("requires x > 5").count(), 2);
    let evaluate = |item: &str, input: &str| {
        kamotsu(
            &out,
            &["learn", "--evaluate", "--item", item, "--input", input],
        )
    };
    fails(
        evaluate("cost::half_learned", "[5]"),
        1,
        "violates the precondition",
    );
    fails(
        evaluate("cost::half_learned", "[-6]"),
        1,
        "outside the range of BigUint",
    );
    fails(
        evaluate("cost::half_learned", "[6, 7]"),
        1,
        "expected 1 input coordinates",
    );
    fails(
        evaluate("cost::half_learned", "[6.0]"),
        1,
        "not an exact integer",
    );
    success(evaluate("cost::half_learned", "[6]"));

    let missing = tmp.path().join("missing");
    let run = learn(&pkg, &["--item", "cost::absent"], &missing);
    fails(run, 1, "unknown function `cost::absent`");

    // A remainder has no model in these families without an error budget.
    let out = tmp.path().join("residue");
    fails(
        learn(&pkg, &["--item", "cost::residue"], &out),
        1,
        "To accept that error, rerun with --max-error",
    );
    assert!(!out.exists());
    // On a small explicit domain a table is complete.
    let args = ["--item", "cost::residue", "--bounds", "[[-10, 10]]"];
    let info = learned(&pkg, &args, &out);
    assert_eq!(info["empirical"]["exhaustive"], true);
    assert_eq!(info["empirical"]["holdout"], Value::Null);
    assert_eq!(info["empirical"]["training"]["inputs"], 21);
    exact(&info["empirical"]["training"]);
}

#[test]
fn comparisons_report_signed_and_absolute_errors() {
    let tmp = Dir::new("exact-compare");
    let c = pow2(900);
    let pkg = package(
        &tmp,
        &format!(
            "pub fn cost(x: BigInt, y: u8) -> BigInt {{ x + (y as BigInt) }}\n\
             pub fn guess(x: BigInt, y: u8) -> BigInt {{ if x < {c} {{ x }} else {{ x + {c} }} }}\n\
             pub fn narrow(x: u32) -> u32 {{ x / 3 }}\n"
        ),
        &format!(
            "pub fn cost(x: BigInt, y: u8) -> BigInt ensures result == x + y;\n\
             example cost(1, 2) admits 3;\nexample cost(1, 2) forbids 4;\n\
             pub fn guess(x: BigInt, y: u8) -> BigInt ensures x < {c} ==> result == x ensures x >= {c} ==> result == x + {c};\n\
             example guess(1, 2) admits 1;\nexample guess(1, 2) forbids 4;\n\
             pub fn narrow(x: u32) -> u32 ensures result == x / 3;\n\
             example narrow(7) admits 2;\nexample narrow(7) forbids 4;\n"
        ),
    );
    let rows: Vec<Vec<BigInt>> = vec![
        vec![5.into(), 7.into()],
        vec![c.clone(), 1.into()],
        vec![9.into(), 0.into()],
    ];
    let names = ["cost::cost", "cost::guess"];
    let report = compare(&pkg, names, None, &rows);
    let errors: Vec<&Value> = report["rows"]
        .as_array()
        .unwrap()
        .iter()
        .map(|r| &r["signed_error"][0])
        .collect();
    assert_eq!(json!(errors), json!(["-7", text(&c - 1), "0"]));
    assert_eq!(report["rows"][0]["absolute_error"], json!(["7"]));
    let total = &report["comparison"];
    assert_eq!(total["exact"], 1);
    assert_eq!(total["max_error"], text(&c - 1));
    assert_eq!(total["total_error"], text(&c + 6));

    let run = |extra: &[&str]| {
        let base = ["learn", "--evaluate", "--item", names[0], "--as", names[1]];
        kamotsu(&pkg, &[&base[..], extra].concat())
    };
    success(run(&["--input", "[5, 7]", "--max-error", "7"]));
    let over = run(&["--input", "[5, 7]", "--max-error", "6"]);
    let record = over.record("learn").unwrap()["report"]["comparison"].clone();
    assert_eq!(record["within_limit"], false);
    fails(over, 1, "maximum error 7 exceeds --max-error 6");
    fails(run(&["--input", "[5, 256]"]), 1, "outside the range of u8");
    fails(
        kamotsu(
            &pkg,
            &[
                "learn",
                "--evaluate",
                "--item",
                names[0],
                "--as",
                "cost::narrow",
                "--input",
                "[5, 7]",
            ],
        ),
        1,
        "matching input and output coordinates",
    );
    let narrow = kamotsu(
        &pkg,
        &[
            "learn",
            "--evaluate",
            "--item",
            "cost::narrow",
            "--input",
            "4294967295",
        ],
    );
    let output = narrow.record("learn").unwrap()["report"]["rows"][0]["output"].clone();
    success(narrow);
    assert_eq!(output, json!(["1431655765"]));
    assert_eq!(
        kamotsu(&pkg, &["learn", "--evaluate", "--item", names[0]]).code,
        2
    );
}

#[test]
fn a_predeclared_target_keeps_its_contract() {
    let tmp = Dir::new("exact-target");
    let k = pow2(260) + 5;
    let pkg = package(
        &tmp,
        &format!(
            "pub fn price(x: BigUint) -> BigUint {{ {k} * x }}\n\
             pub fn quick(x: BigUint) -> BigUint {{ 0 }}\n"
        ),
        &format!(
            "pub fn price(x: BigUint) -> BigUint ensures result == {k} * x;\n\
             example price(1) admits {k};\nexample price(1) forbids 0;\n\
             pub fn quick(x: BigUint) -> BigUint ensures x == 0 ==> result == 0;\n\
             example quick(0) admits 0;\nexample quick(0) forbids 1;\n"
        ),
    );
    let out = tmp.path().join("learned");
    let args = ["--item", "cost::price", "--as", "cost::quick"];
    let info = learned(&pkg, &args, &out);
    assert_eq!(info["formally_established"]["contract"], "declared");
    assert_eq!(info["formally_established"]["error_bound"], Value::Null);
    let spec = "src/cost.spec.mkt";
    assert_eq!(
        fs::read(pkg.join(spec)).unwrap(),
        fs::read(out.join(spec)).unwrap()
    );
    let rows = vec![vec![pow2(3000)]];
    exact(&compare(&pkg, ["cost::price", "cost::quick"], Some(&out), &rows)["comparison"]);
    // An implicit name must not replace an existing function.
    for file in ["src/cost.mkt", spec] {
        let text = fs::read_to_string(pkg.join(file)).unwrap();
        fs::write(pkg.join(file), text.replace("quick", "price_learned")).unwrap();
    }
    let again = tmp.path().join("again");
    fails(
        learn(&pkg, &["--item", "cost::price"], &again),
        1,
        "already exists",
    );
}

#[test]
fn the_published_example_data_learns_and_compares() {
    let tmp = Dir::new("exact-example");
    let example = repo().join("examples/learn-bigint");
    let out = tmp.path().join("learned");
    let data = example.join("observations.json");
    let info = learned(tmp.path(), &["--examples", data.to_str().unwrap()], &out);
    exact(&info["empirical"]["holdout"]);
    proved(&info);
}

/// Run every command of the example's README and look for the output it shows.
#[test]
fn the_bigint_walkthrough_runs_as_written() {
    let readme = fs::read_to_string(repo().join("examples/learn-bigint/README.md")).unwrap();
    let blocks = |kind: &str| -> Vec<String> {
        let open = format!("```{kind}\n");
        let parts = readme.split(open.as_str()).skip(1);
        parts
            .map(|p| p.split("```").next().unwrap().to_string())
            .collect()
    };
    let bin = Path::new(env!("CARGO_BIN_EXE_kamotsu")).parent().unwrap();
    let path = format!("{}:{}", bin.display(), std::env::var("PATH").unwrap());
    let tmp = Dir::new("bigint-walkthrough");
    let run = Command::new("sh")
        .args(["-ec", &blocks("sh").join("\n")])
        .current_dir(repo())
        .env("PATH", path)
        .env("TMPDIR", tmp.path())
        .env("KAMOTSU_EVIDENCE_CACHE", crate::common::shared_cache())
        .output()
        .unwrap();
    let out = String::from_utf8_lossy(&run.stdout);
    assert!(
        run.status.success(),
        "{out}\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    for line in blocks("text").iter().flat_map(|b| b.lines()) {
        assert!(out.contains(line.trim_end_matches(" ...")), "{line}\n{out}");
    }
    for error in ["error    6963720", "error    6978850"] {
        assert!(out.contains(error), "{out}");
    }
    let calls = "after 3 evaluations (target)";
    assert_eq!(out.matches(calls).count(), 2, "{out}");
    assert!(
        out.contains("after 3 new evaluations and 8 saved (target)"),
        "{out}"
    );
}

/// A function needs no contract to be measured. Statements that would need one stay open.
#[test]
fn a_private_function_without_a_contract_can_be_measured() {
    let tmp = Dir::new("exact-private");
    let center: BigInt = pow2(200) + 17;
    let floor: BigInt = -pow2(300) - 5;
    let f = |x: &BigInt| (x - &center) * (x - &center) + &floor;
    let plain = format!(
        "fn calculate(x: BigInt) -> BigInt {{\n    let d = x - {center};\n    d * d + ({floor})\n}}\n"
    );
    let pkg = package(&tmp, &plain, "");
    fs::remove_file(pkg.join("src/cost.spec.mkt")).unwrap();
    let out = tmp.path().join("learned");
    let info = learned(&pkg, &["--item", "cost::calculate"], &out);
    exact(&info["empirical"]["holdout"]);
    proved(&info);
    let facts = &info["formally_established"];
    assert_eq!(facts["error_bound"], Value::Null);
    assert_eq!(
        facts["error_bound_status"],
        "not established, the original function has no postcondition"
    );
    success(kamotsu(&out, &["test", "--native"]));
    let rows: Vec<Vec<BigInt>> = [pow2(4096) + 1, -pow2(1000), center.clone()]
        .into_iter()
        .map(|x| vec![x])
        .collect();
    let names = ["cost::calculate", "cost::calculate_learned"];
    let report = compare(&pkg, names, Some(&out), &rows);
    assert_eq!(report["comparison"]["exact"], 3);
    for (row, x) in report["rows"].as_array().unwrap().iter().zip(&rows) {
        assert_eq!(row["original"][0], text(f(&x[0])));
    }
    let run = kamotsu(&pkg, &["learn", "--item", names[0], "--minimize"]);
    let best = run.record("learn").unwrap()["report"]["best"].clone();
    success(run);
    assert_eq!(best["input"], json!([center.to_string()]));

    // A `requires` clause at the definition limits the samples and the learned function.
    let limited = "fn calculate(x: BigInt) -> BigInt requires x >= 5 { 3 * x + 1 }\n";
    let pkg = package(&tmp, limited, "");
    let out = tmp.path().join("limited");
    let info = learned(&pkg, &["--item", "cost::calculate"], &out);
    exact(&info["empirical"]["holdout"]);
    let spec = fs::read_to_string(out.join("src/cost.spec.mkt")).unwrap();
    assert!(spec.contains("requires x >= 5"), "{spec}");

    // The policy for public functions is unchanged, and it says what to do.
    let pkg = package(&tmp, &format!("pub {plain}"), "");
    let refused = kamotsu(&pkg, &["learn", "--item", names[0], "--minimize"]);
    fails(refused, 1, "src/cost.spec.mkt, or remove `pub`");
    // A learned body still replaces only a declared, public function.
    let two = format!("{plain}fn other(x: BigInt) -> BigInt {{ x }}\n");
    let pkg = package(&tmp, &two, "");
    let replaced = tmp.path().join("replaced");
    let args = ["--item", names[0], "--as", "cost::other"];
    fails(learn(&pkg, &args, &replaced), 1, "sealed postcondition");
    assert!(!replaced.exists());
}
