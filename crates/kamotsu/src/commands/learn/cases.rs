//! Drive learn in-process so the checks also exercise the source fitter,
//! proof replay, validation and publication in the workspace unit suite.
use super::*;
use crate::Reporter;
use serde_json::Value;

mod numeric;
mod probes;
mod published;
mod structured;

fn example(name: &str, module: &str) -> (String, String) {
    let src = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples")
        .join(name)
        .join("src");
    let read = |suffix: &str| {
        fs::read_to_string(src.join(format!("{module}{suffix}")))
            .unwrap()
            .replace("\r\n", "\n")
    };
    (read(".mkt"), read(".spec.mkt"))
}

fn trial(module: &str, implementation: &str, specification: &str, args: &[&str]) -> Option<Value> {
    let scratch = WorkDir::create(&std::env::temp_dir()).unwrap();
    let root = scratch.path().join("input");
    let dest = scratch.path().join("output");
    let src = root.join("src");
    let body = format!("{module}.mkt");
    let spec = format!("{module}.spec.mkt");
    fs::create_dir_all(&src).unwrap();
    // Keep the boxed tree and Vec examples on their original toolchain.
    let (language, profile) = match module {
        "tree" | "window" => ("0.2.0", "makoto-linear/4"),
        _ => ("0.1.0", "makoto-linear/3"),
    };
    let manifest = format!(
        r#"[package]
name = "learned"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "{language}"
proof_profile = "{profile}"

[library]
modules = ["{module}"]
"#
    );
    fs::write(root.join("Kamotsu.toml"), &manifest).unwrap();
    fs::write(src.join(&body), implementation).unwrap();
    fs::write(src.join(&spec), specification).unwrap();

    let mut flags = args.to_vec();
    if !flags.contains(&"--selection") {
        flags.extend(["--selection", "static"]);
    }
    flags.extend(["--out", dest.to_str().unwrap()]);
    let options = Options::parse(&flags.iter().map(|s| s.to_string()).collect::<Vec<_>>()).unwrap();
    assert_eq!(options.native, Some(false));
    let reporter = Reporter::silent();
    let ctx = Ctx::new(root.clone(), &reporter);
    // A rejection is meaningful only for a valid starting package.
    assert!(ctx.load().is_some(), "invalid fixture for {module}");
    let status = run(&ctx, &options);
    assert_eq!(fs::read_to_string(src.join(&body)).unwrap(), implementation);
    assert_eq!(fs::read_to_string(src.join(&spec)).unwrap(), specification);
    assert!(!root.join("learn.json").exists());
    if status == FAILURE {
        assert!(!dest.exists(), "a rejected fit was published");
        return None;
    }
    assert_eq!(status, SUCCESS);
    assert_eq!(
        fs::read_to_string(dest.join("Kamotsu.toml")).unwrap(),
        manifest
    );
    assert_eq!(
        fs::read_to_string(dest.join("src").join(spec)).unwrap(),
        specification
    );
    let report: Value =
        serde_json::from_slice(&fs::read(dest.join("learn.json")).unwrap()).unwrap();
    assert_eq!(report["selection"], "static");
    let Source::Teacher(name) = &options.source else {
        unreachable!()
    };
    assert_eq!(report["item"], name.to_string());
    assert_eq!(report["as"], options.target.to_string());
    let winner = report["selected_attempt"].as_u64().unwrap() as usize;
    assert_eq!(report["attempts"][winner]["accepted"], true);
    assert!(report["attempts"][winner].get("native").is_none());
    // Reload just the published source and compare the reported tree identity.
    fs::remove_file(dest.join("learn.json")).unwrap();
    let published = Ctx::new(dest, &reporter).load().unwrap();
    assert_eq!(report["output_sources"], json!(published.inventory.tree));
    Some(report)
}

fn exercise(module: &str, implementation: &str, specification: &str, args: &[&str]) -> Value {
    trial(module, implementation, specification, args)
        .unwrap_or_else(|| panic!("unexpected refusal for {args:?}"))
}

fn rejected(module: &str, implementation: &str, specification: &str, args: &[&str]) {
    assert!(trial(module, implementation, specification, args).is_none());
}

#[test]
fn lookup_probes_fallbacks_and_validates_the_published_search() {
    let (body, spec) = example("learn", "search");
    let scratch = WorkDir::create(&std::env::temp_dir()).unwrap();
    let keys = scratch.path().join("keys.json");
    let args = [
        "--item",
        "search::binary_search",
        "--as",
        "search::lookup",
        "--keys",
        keys.to_str().unwrap(),
    ];
    fs::write(&keys, "[0,10,20,20,40,50]").unwrap();
    let report = exercise("search", &body, &spec, &args);
    assert_eq!(report["model"]["family"], "guarded-rank");
    assert_eq!(report["model"]["observations"], 4);
    assert_eq!(report["validation"]["inputs"], 6);
    assert_eq!(report["validation"]["direct_hits"], 4);
    assert_eq!(report["validation"]["probe_queries"], 6);
    assert_eq!(report["proof"]["assumptions"], 0);
    fs::write(&keys, "[0,2,1]").unwrap();
    rejected("search", &body, &spec, &args);
}

#[test]
fn sealed_teacher_and_target_must_be_distinct_and_eligible() {
    let (body, spec) = example("learn", "tone");
    for target in ["tone::exact", "other::preview"] {
        rejected(
            "tone",
            &body,
            &spec,
            &["--item", "tone::exact", "--as", target, "--max-error", "1"],
        );
    }
    rejected(
        "tone",
        &body,
        &spec,
        &[
            "--item",
            "tone::exact",
            "--as",
            "tone::preview",
            "--keys",
            "unused.json",
        ],
    );
}

#[test]
fn publication_cannot_create_package_inputs_or_replace_existing_files() {
    let temp = WorkDir::create(&std::env::temp_dir()).unwrap();
    let root = temp.path();
    for name in [
        "src/hidden",
        "proofs/new",
        "Kamotsu.lock",
        "Kamotsu.sources.lock",
        "kotowari.TOML",
    ] {
        assert!(check_output(root, &root.join(name)).is_err());
    }
    let path = root.join("candidate");
    assert!(check_output(root, &path).is_ok());
    fs::write(&path, "keep").unwrap();
    assert!(check_output(root, &path).is_err());
    assert_eq!(fs::read_to_string(path).unwrap(), "keep");
}
