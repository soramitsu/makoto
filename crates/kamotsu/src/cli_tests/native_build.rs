use super::*;

fn preview(root: &Path) -> (String, Vec<u8>) {
    word(root);
    fs::write(
        root.join("Kamotsu.toml"),
        kamotsu::commands::new::manifest("demo"),
    )
    .unwrap();
    fs::write(
        root.join("src/main.mkt"),
        r#"mod word;
fn main() -> u8 { word::value() }
#[test]
fn answer() { let x = word::value(); assert x == 12; }
"#,
    )
    .unwrap();

    let preview = run(root, &["plan"], 0);
    let plan = preview.get("plan");
    assert_eq!(plan["native_tools"]["status"], "not-measured");
    assert!(approval(plan, "build")["approval_digest"].is_null());
    let checked = approval(plan, "check")["approval_digest"].as_str().unwrap();
    let tests = run(root, &["test", "--coverage", "--expect-plan", checked], 0);
    assert_eq!(tests.get("test")["passed"], true);
    let report = root.join("target/coverage/lcov.info");
    let interpreted = fs::read(&report).unwrap();
    assert!(!interpreted.is_empty());

    (checked.to_owned(), interpreted)
}

#[test]
fn unmeasured_plan_allows_interpreted_coverage() {
    let tmp = Scratch::new();
    preview(&tmp.0);
}

#[cfg(target_os = "linux")]
#[cfg_attr(
    not(feature = "linux-recipe-tests"),
    ignore = "requires the Linux release toolchain"
)]
#[test]
fn native_approval_binds_the_recipe_and_reproduces_the_executable() {
    use std::process::Command;

    let tmp = Scratch::new();
    let root = &tmp.0;
    let (checked, interpreted) = preview(root);
    let report = root.join("target/coverage/lcov.info");
    let resolved = run(
        root,
        &[
            "plan",
            "--resolve-tools",
            "--emit",
            "native.json",
            "--for",
            "build",
        ],
        0,
    );
    let plan = resolved.get("plan");
    assert_eq!(plan["native_tools"]["status"], "resolved", "{plan}");
    let native = approval(plan, "build")["approval_digest"].as_str().unwrap();
    assert_ne!(native, checked);
    assert_eq!(approval(plan, "test-native")["approval_digest"], native);
    let denied = run(root, &["build", "--expect-plan", &checked], 1);
    assert_eq!(denied.get("diagnostic")["code"], "K0007");
    run(
        root,
        &[
            "build",
            "--expect-plan",
            native,
            "--plan-file",
            "native.json",
        ],
        0,
    );
    let exe = format!("demo{}", std::env::consts::EXE_SUFFIX);
    assert_eq!(
        Command::new(root.join("target/debug").join(&exe))
            .status()
            .unwrap()
            .code(),
        Some(12)
    );

    let compared = run(
        root,
        &["test", "--native", "--coverage", "--expect-plan", native],
        0,
    );
    let native_cases: Vec<_> = compared
        .0
        .iter()
        .filter(|m| m["mode"] == "native")
        .collect();
    assert_eq!(native_cases.len(), 3);
    assert!(native_cases
        .iter()
        .all(|m| m["passed"] == true && m["skipped"] == false));
    assert_eq!(fs::read(&report).unwrap(), interpreted);

    let planned = run(
        root,
        &[
            "plan",
            "--release",
            "--emit",
            "release.json",
            "--for",
            "release",
        ],
        0,
    );
    let approved = approval(planned.get("plan"), "release")["approval_digest"]
        .as_str()
        .unwrap();
    let built = run(
        root,
        &[
            "build",
            "--release", "--unreviewed",
            "--expect-plan",
            approved,
            "--plan-file",
            "release.json",
        ],
        0,
    );
    let release = built.get("release");
    let dir = Path::new(release["generation"].as_str().unwrap());
    let cert = dir.join("demo.ofuda");
    let artifact = dir.join(exe);
    let verify = |path: &Path, code| {
        run(
            root,
            &["verify", "--unreviewed", cert.to_str().unwrap(), path.to_str().unwrap()],
            code,
        )
    };
    assert_eq!(
        verify(&artifact, 0).get("verify")["artifact"],
        release["artifact"]
    );
    assert_eq!(Command::new(&artifact).status().unwrap().code(), Some(12));
    let rebuilt = run(root, &["build", "--release", "--unreviewed", "--locked"], 0);
    assert_eq!(rebuilt.get("release")["ofuda"], release["ofuda"]);
    let history = run(root, &["why", "--rebuild", "native"], 0);
    assert_eq!(history.get("rebuild")["exit_code"], 0);

    let mut changed = fs::read(&artifact).unwrap();
    changed.push(0);
    let altered = root.join("altered");
    fs::write(&altered, changed).unwrap();
    let refused = verify(&altered, 1);
    assert!(refused.get("diagnostic")["message"]
        .as_str()
        .unwrap()
        .contains("differs from the presented artifact"));
}

#[test]
fn a_clock_read_changes_the_checked_build_host_requirements() {
    let tmp = Scratch::new();
    run(&tmp.0, &["new", "clock"], 0);
    let root = tmp.0.join("clock");
    let source = root.join("src/main.mkt");
    fs::write(
        &source,
        "fn main() -> u8 uses io { let now = os_unix_seconds(); 0 }\n",
    )
    .unwrap();
    let preview = run(&root, &["plan"], 0);
    let host = &preview.get("plan")["host_libraries"];
    assert_eq!(host["status"], "not-measured");
    assert_eq!(host["operations"], json!(["operating system"]));
    assert!(invoke(&root, &["plan"], 0).contains("operating system host operations"));
    let release = run(&root, &["plan", "--release"], 0);
    assert_eq!(
        release.get("plan")["host_libraries"]["status"],
        "not-applicable"
    );
    fs::write(source, "fn main() -> u8 uses io { 0 }\n").unwrap();
    let plain = run(&root, &["plan"], 0);
    assert_eq!(
        plain.get("plan")["host_libraries"]["status"],
        "not-applicable"
    );
}
