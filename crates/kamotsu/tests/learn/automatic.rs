//! Fit a fresh public function without predeclaring its interface or body.
use super::{copy_package, kamotsu, learn, repo, report, same_file, success, Dir};
use makoto_core::{FnId, IntTy, QName};
use makoto_interp::{Interpreter, Outcome, Value};
use std::fs;

#[test]
fn labeled_examples_alone_produce_a_checked_standalone_library() {
    let tmp = Dir::new("learn-examples");
    let root = tmp.path();
    let out = root.join("learned");
    let examples = root.join("pairs.json");
    let data = "[[0,10],[31,72],[32,75],[96,201],[255,520]]";
    fs::write(&examples, data).unwrap();
    let run = learn(
        root,
        &[
            "--examples",
            "pairs.json",
            "--as",
            "model::predict",
            "--architecture",
            "affine",
            "--max-error",
            "1",
        ],
        &out,
    );
    let record = run.record("learn").cloned();
    success(run);
    let info: serde_json::Value =
        serde_json::from_slice(&fs::read(out.join("learn.json")).unwrap()).unwrap();
    assert_eq!(record.unwrap()["report"], info);
    assert_eq!(info["as"], "model::predict");
    assert_eq!(info["selection"], "static");
    assert!(info.get("teacher_model").is_none());
    assert_eq!(info["model"]["family"], "affine");
    let validation = &info["validation"];
    assert_eq!(validation["sampling"], "examples");
    assert!(validation["labels_digest"].is_string());
    assert!(validation.get("teacher_steps").is_none());
    assert_eq!(validation["exhaustive"], false);
    assert_eq!(validation["inputs"], 5);
    assert_eq!(validation["exact"], 3);
    assert_eq!(validation["max_error"], 1);
    assert_eq!(info["proof"]["assumptions"], 0);
    assert!(!root.join("Kamotsu.toml").exists());
    assert_eq!(fs::read_to_string(&examples).unwrap(), data);
    for path in ["Kamotsu.toml", "src/model.mkt", "src/model.spec.mkt"] {
        assert!(out.join(path).is_file(), "{path}");
    }

    // Recheck the published source independently and call it on unseen inputs.
    fs::remove_file(examples).unwrap();
    fs::remove_file(out.join("learn.json")).unwrap();
    success(kamotsu(&out, &["check"]));
    success(kamotsu(&out, &["test"]));
    let package = kamotsu::load(&out).unwrap();
    let p = package.program();
    let id = p
        .fns
        .iter()
        .position(|f| f.name == QName::new("model", "predict"))
        .unwrap();
    let interpreter = Interpreter::new(p).unwrap();
    for (x, expected) in [(32, 74), (77, 164), (254, 518)] {
        let result = interpreter
            .run_function(
                FnId(id as u32),
                &[Value::int(x, IntTy::U8)],
                &[],
                &mut std::io::sink(),
            )
            .unwrap();
        assert!(result.contracts_ok());
        assert_eq!(
            result.outcome,
            Outcome::Returned(Value::int(expected, IntTy::U16))
        );
    }
}

#[test]
fn error_tree_fits_the_requested_tolerance_with_one_split() {
    let temp = Dir::new("learn-error-tree");
    let root = temp.path();
    let out = root.join("out");
    fs::write(
        root.join("pairs.json"),
        "[[0,0],[1,0],[2,0],[3,2],[4,3],[5,5]]",
    )
    .unwrap();
    success(learn(
        root,
        &[
            "--examples",
            "pairs.json",
            "--as",
            "model::preview",
            "--architecture",
            "error-tree",
            "--max-error",
            "1",
        ],
        &out,
    ));
    let info: serde_json::Value =
        serde_json::from_slice(&fs::read(out.join("learn.json")).unwrap()).unwrap();
    let model = &info["model"];
    assert_eq!(model["family"], "error-tree");
    assert_eq!(model["tree"]["threshold"], 3);
    assert_eq!(model["refit_rows"], 6);
    let trial = &model["trials"][model["selected_trial"].as_u64().unwrap() as usize];
    assert_eq!(trial["capacity"], 1);
    assert_eq!(trial["refit_rows"], 6);
    assert_eq!(info["validation"]["exact"], 0);
    assert_eq!(info["validation"]["max_error"], 1);
    assert_eq!(info["proof"]["assumptions"], 0);
    success(kamotsu(&out, &["check"]));
    super::shapes::check(
        &out,
        "model",
        [(3, 1), (4, 4), (255, 4)]
            .map(|(x, y)| (vec![Value::int(x, IntTy::U8)], Value::int(y, IntTy::U8)))
            .into(),
    );
}

#[test]
fn boosted_fits_signed_steps_and_refuses_unrepresentable_interactions() {
    let temp = Dir::new("learn-boosted");
    let root = temp.path();
    let out = root.join("fit");
    let args = [
        "--examples",
        "table.json",
        "--as",
        "model::preview",
        "--architecture",
        "boosted",
        "--optimize",
        "size",
        "--max-error",
        "0",
    ];
    let write_table = |parity: bool| {
        let rows: Vec<_> = (0..64)
            .map(|i| {
                let x = [i / 16, (i / 4) % 4, i % 4];
                let [a, b, c] = x.map(|v| v / 2);
                let y = if parity {
                    a ^ b ^ c
                } else {
                    1 + 4 * a - 3 * b + 2 * c
                };
                (x, y)
            })
            .collect();
        let table = serde_json::json!({
            "input_types": ["u8", "u8", "u8"], "output_type": "i8", "examples": rows,
        });
        fs::write(root.join("table.json"), table.to_string()).unwrap();
    };
    write_table(true);
    let refused = learn(root, &args, &out);
    assert!(refused.has_error("K0603"), "{}", refused.summary());
    assert!(!out.exists());

    write_table(false);
    success(learn(root, &args, &out));
    let info: serde_json::Value =
        serde_json::from_slice(&fs::read(out.join("learn.json")).unwrap()).unwrap();
    let model = &info["model"];
    assert_eq!(model["family"], "boosted");
    assert_eq!(model["architecture"], "boosted");
    assert_eq!(model["bias"], 1);
    let trees = model["trees"].as_array().unwrap();
    assert!((2..=3).contains(&trees.len()));
    let trials = model["trials"].as_array().unwrap();
    assert_eq!(trials.len(), 6);
    for (trial, (depth, count)) in trials
        .iter()
        .zip([1, 2].into_iter().flat_map(|d| [2, 4, 8].map(|n| (d, n))))
    {
        assert_eq!(trial["depth_limit"], depth);
        assert_eq!(trial["capacity"], count);
        assert_eq!(trial["refit_rows"], 64);
    }
    assert_eq!(info["validation"]["exact"], 64);
    assert_eq!(info["proof"]["assumptions"], 0);
    success(kamotsu(&out, &["check"]));
    super::shapes::check(
        &out,
        "model",
        [([255, 2, 0], 2), ([0, 255, 0], -2), ([2, 0, 4], 7)]
            .map(|(xs, y)| {
                (
                    xs.map(|x| Value::int(x, IntTy::U8)).into(),
                    Value::int(y, IntTy::I8),
                )
            })
            .into(),
    );
}

#[test]
fn typed_tables_preserve_argument_order_and_array_outputs() {
    let tmp = Dir::new("learn-example-columns");
    let root = tmp.path();
    let out = root.join("learned");
    fs::write(
        root.join("table.json"),
        r#"{"input_types":["u8","u16"], "output_type":"u16", "examples":[
            [[0,0], [0,0]], [[1,0], [0,1]], [[0,1], [1,0]], [[1,1], [1,1]]
        ]}"#,
    )
    .unwrap();
    success(learn(
        root,
        &[
            "--examples",
            "table.json",
            "--as",
            "pairs::preview",
            "--architecture",
            "affine",
            "--max-error",
            "0",
        ],
        &out,
    ));
    // All observations fit in u8. The wider explicit types still apply.
    super::shapes::check(
        &out,
        "pairs",
        vec![(
            vec![Value::int(23, IntTy::U8), Value::int(500, IntTy::U16)],
            super::shapes::array(&[500, 23], IntTy::U16),
        )],
    );
}

#[test]
fn incompatible_options_bad_labels_and_unfit_data_publish_nothing() {
    let tmp = Dir::new("learn-examples-refused");
    let root = tmp.path();
    let out = root.join("learned");
    let examples = root.join("pairs.json");
    fs::write(&examples, "[[0,1],[1,2]]").unwrap();
    let args = [
        "--examples",
        "pairs.json",
        "--as",
        "model::predict",
        "--max-error",
        "0",
    ];
    for extra in [
        ["--item", "model::original"],
        ["--inputs", "pairs.json"],
        ["--samples", "32"],
        ["--probes", "2"],
        ["--selection", "native"],
        ["--prove-equivalent", "all"],
        ["--keys", "pairs.json"],
        ["--examples", "pairs.json"],
    ] {
        let run = learn(root, &[&args[..], &extra].concat(), &out);
        assert_eq!(run.code, 2, "{extra:?}: {}", run.summary());
        assert!(!out.exists());
    }
    let constant = [&args[..], &["--architecture", "constant"]].concat();
    for data in ["[]", "[[0,1],[0,1]]", "[[0,1],[2,3,1]]", "[[0,1],[1,2]]"] {
        fs::write(&examples, data).unwrap();
        let run = learn(root, &constant, &out);
        assert_eq!(run.code, 1, "{data}: {}", run.summary());
        assert!(run.has_error("K0603"), "{}", run.summary());
        assert!(run.record("learn").is_none());
        assert!(!out.exists());
    }
}

#[test]
fn a_teacher_can_generate_named_and_default_targets_in_a_separate_package() {
    let tmp = Dir::new("learn-fresh");
    let source = repo().join("examples/learn-general");
    let pkg = tmp.path().join("original");
    fs::create_dir(&pkg).unwrap();
    copy_package(&source, &pkg);
    for (module, teacher, target, options, inputs, exact, error) in [
        (
            "calibration",
            "corrected",
            "fresh",
            ["--as", "calibration::fresh"],
            256,
            128,
            "1",
        ),
        (
            "contrast",
            "distance",
            "distance_learned",
            ["--samples", "32"],
            32,
            32,
            "0",
        ),
    ] {
        let item = format!("{module}::{teacher}");
        let out = tmp.path().join(module);
        let args = [
            "--item",
            &item,
            "--max-error",
            error,
            "--selection",
            "static",
            options[0],
            options[1],
        ];
        success(learn(&pkg, &args, &out));
        let info = report(&out, &item, &format!("{module}::{target}"));
        assert_eq!(info["validation"]["inputs"], inputs);
        assert_eq!(info["validation"]["exact"], exact);
        assert_eq!(info["proof"]["assumptions"], 0);
        for suffix in ["mkt", "spec.mkt"] {
            let file = format!("src/{module}.{suffix}");
            same_file(&source, &pkg, &file);
            let original = fs::read_to_string(pkg.join(&file)).unwrap();
            let published = fs::read_to_string(out.join(&file)).unwrap();
            assert!(published.contains(original.trim_end()), "{file}");
            assert!(published.contains(&format!("pub fn {target}(")), "{file}");
        }
        same_file(&pkg, &out, "Kamotsu.toml");
        assert!(!pkg.join("learn.json").exists());
        assert!(!pkg.join("Kamotsu.lock").exists());
        success(kamotsu(&out, &["check"]));
    }
}

#[test]
fn labeled_fits_honor_a_predeclared_contract_and_explicit_types() {
    let tmp = Dir::new("learn-example-contract");
    let pkg = tmp.path().join("original");
    fs::create_dir(&pkg).unwrap();
    copy_package(&repo().join("examples/learn-general"), &pkg);
    let output = tmp.path().join("fit");
    let data = pkg.join("examples.json");
    let args = [
        "--examples",
        "examples.json",
        "--as",
        "calibration::preview",
        "--architecture",
        "affine",
    ];
    for rows in [
        "[[0,1],[1,1]]", // Fits perfectly but violates the sealed postcondition.
        "[[0,10],[256,522]]",
        "[[false,10],[true,12]]",
        r#"{"output_type":"u8","examples":[[0,10],[1,12]]}"#,
    ] {
        fs::write(&data, rows).unwrap();
        let run = learn(&pkg, &args, &output);
        assert_eq!(run.code, 1, "{rows}: {}", run.summary());
        assert!(!output.exists());
    }
    fs::write(&data, "[[0,10],[1,12],[2,14]]").unwrap();
    success(learn(&pkg, &args, &output));
    same_file(&pkg, &output, "src/calibration.spec.mkt");
    let info: serde_json::Value =
        serde_json::from_slice(&fs::read(output.join("learn.json")).unwrap()).unwrap();
    assert_eq!(info["validation"]["exact"], 3);
    assert!(info.get("item").is_none());
    assert!(info.get("generated_target").is_none());
}

#[test]
fn inferred_names_do_not_replace_an_existing_body_and_review_pins_still_apply() {
    let tmp = Dir::new("learn-default-target");
    let root = tmp.path();
    fs::write(root.join("rows.json"), "[[false,true],[true,false]]").unwrap();
    let first = root.join("first");
    let out = root.join("out");
    success(learn(root, &["--examples", "rows.json"], &first));
    let info: serde_json::Value =
        serde_json::from_slice(&fs::read(first.join("learn.json")).unwrap()).unwrap();
    assert_eq!(info["as"], "model::predict");
    let pin = info["review_digest"].as_str().unwrap();
    let collision = learn(&first, &["--examples", "../rows.json"], &out);
    assert!(collision.has_error("K0603"), "{}", collision.summary());
    assert!(!out.exists());
    let args = [
        "--item",
        "model::predict",
        "--max-error",
        "0",
        "--selection",
        "static",
    ];
    let changed = learn(
        &first,
        &[&args[..], &["--expect-review", pin]].concat(),
        &out,
    );
    assert_eq!(changed.code, 1, "{}", changed.summary());
    assert!(!out.exists());
    success(learn(&first, &args, &out));
    assert!(fs::read_to_string(out.join("src/model.mkt"))
        .unwrap()
        .contains("pub fn predict_learned("));
}

#[test]
fn a_lone_teacher_with_examples_in_its_implementation_needs_no_wrapper() {
    let tmp = Dir::new("learn-teacher-only");
    let root = tmp.path();
    fs::create_dir(root.join("src")).unwrap();
    fs::write(root.join("Kamotsu.toml"), "[package]\nname = \"single\"\nversion = \"0.1.0\"\nedition = \"2027\"\n[toolchain]\nmakoto = \"0.1.0\"\n[library]\nmodules = [\"scale\"]\n").unwrap();
    fs::write(
        root.join("src/scale.spec.mkt"),
        "pub fn twice(x: u8) -> u16 ensures result == 2 * x;\n",
    )
    .unwrap();
    let implementation = "pub fn twice(x: u8) -> u16 { 2 * (x as u16) }\nexample twice(42) admits 84;\nexample twice(3) forbids 7;\n";
    fs::write(root.join("src/scale.mkt"), implementation).unwrap();
    let out = root.join("generated");
    success(learn(
        root,
        &[
            "--item",
            "scale::twice",
            "--selection",
            "static",
            "--max-error",
            "0",
        ],
        &out,
    ));
    let info = report(&out, "scale::twice", "scale::twice_learned");
    assert_eq!(info["validation"]["exact"], 256);
    assert_eq!(info["generated_target"]["contract"], "teacher");
    let source = fs::read_to_string(out.join("src/scale.mkt")).unwrap();
    assert!(source.starts_with(implementation));
    assert!(source.contains("example twice_learned(42) admits 84;"));
    assert!(!source.contains("unreachable"));
    success(kamotsu(&out, &["test", "--native"]));
}

#[test]
fn examples_respect_the_package_policy_and_source_lock() {
    let tmp = Dir::new("learn-example-policy");
    let root = tmp.path();
    let out = root.join("out");
    fs::write(root.join("points.json"), "[[0,2],[1,3],[2,4]]").unwrap();
    let args = ["--examples", "points.json", "--as", "calibration::custom"];
    fs::write(root.join("Kamotsu.sources.lock"), "invalid lock").unwrap();
    assert_ne!(learn(root, &args, &out).code, 0);
    assert!(!out.exists());
    fs::remove_file(root.join("Kamotsu.sources.lock")).unwrap();

    fs::create_dir_all(root.join("src")).unwrap();
    fs::write(root.join("Kamotsu.toml"), "[package]\nname = \"observed\"\nversion = \"0.1.0\"\nedition = \"2027\"\n[toolchain]\nmakoto = \"0.1.0\"\n[library]\nmodules = [\"calibration\"]\n").unwrap();
    fs::write(
        root.join("src/calibration.mkt"),
        "fn private_value() -> u8 { 42 }\n",
    )
    .unwrap();
    fs::write(
        root.join("Kotowari.toml"),
        "[specification]\npositive_examples = 2\nnegative_examples = 2\n",
    )
    .unwrap();
    success(learn(root, &args, &out));
    let spec = fs::read_to_string(out.join("src/calibration.spec.mkt")).unwrap();
    assert_eq!(spec.matches(" admits ").count(), 2);
    assert_eq!(spec.matches(" forbids ").count(), 2);
    same_file(root, &out, "Kotowari.toml");
}
