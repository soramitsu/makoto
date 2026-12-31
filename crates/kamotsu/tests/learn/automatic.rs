//! Fit a fresh public function without predeclaring its interface or body.
use super::{copy_package, kamotsu, learn, repo, report, same_file, success, Dir};
use std::fs;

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
