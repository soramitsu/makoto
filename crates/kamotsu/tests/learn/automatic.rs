//! Fit a fresh public function without predeclaring its interface or body.
use super::{copy_package, kamotsu, learn, repo, report, same_file, success, Dir};
use std::fs;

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
