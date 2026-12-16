//! Only local commits and scratch source stores participate in these tests.
use super::*;
#[path = "../../tests/common/local_catalog.rs"]
mod local_catalog;
use local_catalog::{catalog, commit, manifest, repository, write_catalog};

#[test]
fn strict_catalog_update_requires_review_of_the_certificate_for_this_exact_pair() {
    let tmp = Scratch::new();
    let control = tmp.0.join("current");
    let candidate = tmp.0.join("candidate");
    let repos = tmp.0.join("repos");
    for dir in [&control, &candidate] {
        fs::create_dir(dir).unwrap();
    }
    let app = repository(&repos, "app", &["leaf"]);
    fs::write(
        app.join("Kotowari.toml"),
        "[updates]\nrequire_certified = true\n",
    )
    .unwrap();
    commit(&app);
    let leaf = repository(&repos, "leaf", &[]);
    let path = repos.join("sources.toml");
    let refresh = || write_catalog(&path, &catalog(&repos, &["app", "leaf"]));
    refresh();
    let fetch = [
        "fetch",
        "--catalog",
        "../repos/sources.toml",
        "--root",
        "app",
    ];
    run(&control, &fetch, 0);
    let lock = control.join("Kamotsu.sources.lock");
    let original = fs::read(&lock).unwrap();
    fs::write(
        leaf.join("src/leaf.mkt"),
        "pub struct Added { pub n: u8 }\n",
    )
    .unwrap();
    commit(&leaf);
    refresh();
    run(&candidate, &fetch, 0);

    let preview = [
        "update",
        "leaf",
        "--catalog",
        "../repos/sources.toml",
        "--preview",
    ];
    let apply = |id: &str, code| {
        run(
            &control,
            &[
                "update",
                "leaf",
                "--catalog",
                "../repos/sources.toml",
                "--apply",
                id,
            ],
            code,
        )
    };
    let pending = run(&control, &preview, 0);
    let review = pending.get("update");
    assert_eq!(review["apply_allowed"], false);
    assert_eq!(review["compatibility"][0]["label"], "unchecked");
    let stale = review["proposal_digest"].as_str().unwrap();
    assert_eq!(apply(stale, 1).get("diagnostic")["code"], "K0012");
    assert_eq!(fs::read(&lock).unwrap(), original);

    let proof = run(
        &control,
        &[
            "compat",
            "--from",
            ".",
            "--to",
            "../candidate",
            "--subject",
            "leaf",
        ],
        0,
    );
    let certificate = proof.get("compat");
    assert_eq!(certificate["verdict"], "compatible");
    let reviewed = run(&control, &preview, 0);
    let approved = reviewed.get("update");
    assert_eq!(approved["apply_allowed"], true);
    let row = &approved["compatibility"][0];
    assert_eq!(row["label"], "certified_compatible");
    for key in ["from", "to", "certificate"] {
        assert_eq!(row[key], certificate[key]);
    }
    assert!(invoke(&control, &preview, 0).contains("certified compatible"));
    assert!(apply(stale, 1)
        .get("diagnostic")
        .to_string()
        .contains("proposal differs"));
    assert_eq!(fs::read(&lock).unwrap(), original);
    let installed = apply(approved["proposal_digest"].as_str().unwrap(), 0);
    assert_eq!(installed.get("update")["applied"], true);
    assert_eq!(
        fs::read(&lock).unwrap(),
        fs::read(candidate.join("Kamotsu.sources.lock")).unwrap()
    );
}

fn version(repos: &Path, name: &str, number: &str, declarations: &str) -> String {
    let checkout = repos.join(name);
    if !checkout.exists() {
        repository(repos, name, &[]);
    }
    let text = manifest(name, &[]).replacen("0.1.0", number, 1);
    fs::write(
        checkout.join("Kamotsu.toml"),
        format!("{text}{declarations}"),
    )
    .unwrap();
    commit(&checkout);
    let pins = catalog(repos, &[name]);
    let (_, fields) = pins[name].split_once('\n').unwrap();
    format!("[[packages]]\nname={name:?}\nversion={number:?}\n{fields}")
}

fn index(root: &Path, file: &str, records: &[&str]) -> String {
    fs::write(
        root.join(file),
        format!("format=1\nregistry='example'\n{}", records.concat()),
    )
    .unwrap();
    run(root, &["registry", "digest", file], 0).get("registry-index")["index_digest"]
        .as_str()
        .unwrap()
        .to_owned()
}

#[test]
fn a_yanked_floor_fails_only_its_cases_and_never_moves_the_editable_lock() {
    let tmp = Scratch::new();
    let repos = tmp.0.join("repos");
    let app = tmp.0.join("app");
    library(
        &app,
        "app",
        "left={registry='example', version='^1'}\nright={registry='example', version='^1'}",
        "",
    );
    let left = version(&repos, "left", "1.0.0", "");
    let later = version(&repos, "left", "1.1.0", "");
    let right = version(&repos, "right", "1.0.0", "");
    let yanked = format!("{left}yanked=true\nadvisory='withdrawn floor'\n");
    let old = index(&repos, "old.toml", &[&left, &right]);
    let reviewed = index(&repos, "index.toml", &[&yanked, &later, &right]);
    let diff = run(&repos, &["registry", "diff", "old.toml", "index.toml"], 0);
    assert_eq!(diff.get("registry-diff")["extends"], true);
    let file = "../repos/index.toml";
    run(&app, &["fetch", "--index", file, "--expect-index", &old], 1);
    assert!(!app.join("Kamotsu.sources.lock").exists());
    run(
        &app,
        &["fetch", "--index", file, "--expect-index", &reviewed],
        0,
    );
    let lock = app.join("Kamotsu.sources.lock");
    let before = fs::read(&lock).unwrap();
    let result = run(
        &app,
        &[
            "test",
            "--bounds",
            "--index",
            file,
            "--expect-index",
            &reviewed,
        ],
        1,
    );
    assert_eq!(result.get("bounds")["cases"], 3);
    let cases: Vec<_> = result
        .0
        .iter()
        .filter(|m| m["kind"] == "bounds_case")
        .collect();
    assert_eq!(cases.len(), 3);
    for case in cases {
        if case["package"] == "right" {
            assert_eq!(case["passed"], true);
            assert!(case["lock"].is_string());
        } else {
            assert_eq!(case["passed"], false);
            assert_eq!(case["stage"], "floor");
            assert!(case["lock"].is_null());
        }
    }
    assert_eq!(fs::read(&lock).unwrap(), before);
    assert!(!app.join("Kamotsu.lock").exists());
}

#[test]
fn registry_root_pin_and_dependency_routes_survive_an_offline_bundle_round_trip() {
    let tmp = Scratch::new();
    let repos = tmp.0.join("repos");
    let control = tmp.0.join("control");
    fs::create_dir(&control).unwrap();
    let leaf = version(&repos, "leaf", "1.0.0", "");
    let newer = version(&repos, "leaf", "1.2.0", "");
    let app = version(
        &repos,
        "app",
        "2.0.0",
        "leaf={registry='example',version='^1'}\n",
    );
    let expected = index(&repos, "index.toml", &[&app, &leaf, &newer]);
    let fetched = run(
        &control,
        &[
            "fetch",
            "--index",
            "../repos/index.toml",
            "--expect-index",
            &expected,
            "--root",
            "app",
            "--version",
            "^2",
            "--pin",
            "leaf=1.0.0",
        ],
        0,
    );
    let digest = fetched.get("fetch")["source_lock"].as_str().unwrap();
    assert_eq!(
        run(&control, &["why", "leaf"], 0).get("why")["version"],
        "1.0.0"
    );
    assert!(invoke(&control, &["plan", "--release"], 0).contains(&expected));
    run(&control, &["bundle", "export", "../portable"], 0);
    fs::rename(&repos, tmp.0.join("offline")).unwrap();
    run(
        &control,
        &[
            "bundle",
            "verify",
            "../portable",
            "--expect-source-lock",
            digest,
        ],
        0,
    );
    run(
        &control,
        &[
            "bundle",
            "verify",
            "../portable",
            "--expect-source-lock",
            &expected,
        ],
        1,
    );
    let portable = tmp.0.join("portable");
    let why = run(&portable, &["why", "leaf"], 0);
    assert_eq!(why.get("why")["paths"], json!([["app", "leaf"]]));
    assert_eq!(why.get("why")["version"], "1.0.0");
}

#[test]
fn editable_override_must_resolve_to_the_reviewed_siblings_and_registry_requests() {
    let tmp = Scratch::new();
    let repos = tmp.0.join("repos");
    let root = tmp.0.join("app");
    let request = "leaf={registry='example',version='^1'}\n";
    let dependencies = format!("{request}local={{path='../local'}}\n");
    library(&root, "app", "middle={path='middle'}", "");
    library(&root.join("middle"), "middle", &dependencies, "");
    library(&root.join("local"), "local", "", "");
    library(&root.join("other"), "local", "", "");
    let leaf = version(&repos, "leaf", "1.0.0", "");
    let expected = index(&repos, "index.toml", &[&leaf]);
    run(
        &root,
        &[
            "fetch",
            "--index",
            "../repos/index.toml",
            "--expect-index",
            &expected,
        ],
        0,
    );
    let lock = root.join("Kamotsu.sources.lock");
    let before = fs::read(&lock).unwrap();
    let alternate = root.join("alternate");
    let plan = ["plan", "--replace", "middle=alternate"];
    library(&alternate, "middle", &dependencies, "");
    assert_eq!(
        run(&root, &plan, 0).get("plan")["replacements"]
            .as_array()
            .unwrap()
            .len(),
        1
    );
    for (deps, reason) in [
        (
            dependencies.replace("../local", "../other"),
            "expected editable package",
        ),
        (dependencies.replace("^1", "~1.0"), "no matching request"),
        (dependencies.replace("example", "other"), "does not select"),
    ] {
        library(&alternate, "middle", &deps, "");
        let denied = run(&root, &plan, 1);
        assert!(
            denied.get("diagnostic").to_string().contains(reason),
            "{:?}",
            denied.0
        );
    }
    // An override cannot hide changes in the original editable declarations.
    library(&alternate, "middle", &dependencies, "");
    library(
        &root.join("middle"),
        "middle",
        "leaf={registry='example',version='~1.0'}\nother={path='../other'}",
        "",
    );
    let changed = run(&root, &plan, 1);
    let detail = changed.get("diagnostic").to_string();
    assert!(
        detail.contains("changed dependencies.leaf")
            && detail.contains("removed dependencies.local"),
        "{detail}"
    );
    assert_eq!(fs::read(lock).unwrap(), before);
}

#[test]
fn reconciliation_explains_forced_versions_and_both_changes_of_source() {
    let tmp = Scratch::new();
    let repos = tmp.0.join("repos");
    let root = tmp.0.join("app");
    let old = version(&repos, "leaf", "1.0.0", "");
    let new = version(&repos, "leaf", "2.0.0", "");
    let left = version(&repos, "left", "1.0.0", "");
    let right = version(&repos, "right", "1.0.0", "");
    let digest = index(&repos, "index.toml", &[&old, &new, &left, &right]);
    let file = "../repos/index.toml";
    let set = |local: &str, pinned: &str, major: u8| {
        library(&root.join(local), local, "", "");
        library(&root, "app", &format!("{local}={{path='{local}'}}\n{pinned}={{registry='example',version='^1'}}\nleaf={{registry='example',version='^{major}'}}"), "");
    };
    set("left", "right", 1);
    run(
        &root,
        &["fetch", "--index", file, "--expect-index", &digest],
        0,
    );
    let lock = root.join("Kamotsu.sources.lock");
    let before = fs::read(&lock).unwrap();
    let preview = ["update", "--index", file, "--preview"];
    let unchanged = run(&root, &preview, 1);
    assert!(unchanged
        .get("diagnostic")
        .to_string()
        .contains("nothing to reconcile"));
    set("right", "left", 2);
    for (name, reason) in [
        ("left", "has no pin to update"),
        ("right", "reports its transition"),
        ("other", "outside the source closure"),
    ] {
        let rejected = run(&root, &["update", name, "--index", file, "--preview"], 1);
        assert!(rejected.get("diagnostic").to_string().contains(reason));
    }
    let result = run(&root, &preview, 0);
    let review = result.get("update");
    assert_eq!(
        review["transitions"],
        json!([
            {"package":"left","old":"editable","new":"registry"},
            {"package":"right","old":"registry","new":"editable"}
        ])
    );
    let forced = &review["forced"][0];
    assert_eq!(forced["package"], "leaf");
    assert_eq!(forced["old"]["version"], "1.0.0");
    assert_eq!(forced["new"]["version"], "2.0.0");
    assert_eq!(forced["causes"][0]["package"], "app");
    assert!(invoke(&root, &preview, 0).contains("[dependencies.leaf]"));
    assert_eq!(fs::read(&lock).unwrap(), before);
    let approved = review["proposal_digest"].as_str().unwrap();
    run(&root, &["update", "--index", file, "--apply", approved], 0);
    assert_ne!(fs::read(&lock).unwrap(), before);
    let why = run(&root, &["why", "leaf"], 0);
    assert_eq!(why.get("why")["version"], "2.0.0");
    run(&root, &["check"], 0);
}

#[test]
fn release_verification_distinguishes_portable_pins_from_in_place_editable_locks() {
    use std::path::PathBuf;
    let tmp = Scratch::new();
    let repos = tmp.0.join("repos");
    let plain = tmp.0.join("plain");
    let mixed = tmp.0.join("mixed");
    let pinned = tmp.0.join("pinned");
    library(&plain, "leaf", "", "");
    library(&mixed, "app", "leaf={registry='example',version='^1'}", "");
    fs::create_dir(&pinned).unwrap();
    let leaf = version(&repos, "leaf", "1.0.0", "");
    let later = version(&repos, "leaf", "1.1.0", "");
    let expected = index(&repos, "index.toml", &[&leaf, &later]);
    let fetch = |root: &Path, extra: &[&str]| {
        let mut args = vec![
            "fetch",
            "--index",
            "../repos/index.toml",
            "--expect-index",
            &expected,
        ];
        args.extend_from_slice(extra);
        run(root, &args, 0).get("fetch")["source_lock"]
            .as_str()
            .unwrap()
            .to_owned()
    };
    let local = fetch(&mixed, &["--pin", "leaf=1.0.0"]);
    let portable = fetch(&pinned, &["--root", "leaf", "--version", "^1"]);
    let build = |root: &Path, name: &str| {
        let report = run(root, &["build", "--release", "--unreviewed"], 0);
        PathBuf::from(report.get("release")["generation"].as_str().unwrap()).join(name)
    };
    let v1 = build(&plain, "leaf");
    let v2 = build(&pinned, "leaf");
    let v3 = build(&mixed, "app");
    let verify = |root: &Path, artifact: &Path, expected: Option<&str>, code| {
        let cert = artifact.with_extension("ofuda");
        let mut args = vec!["verify", "--unreviewed", cert.to_str().unwrap(), artifact.to_str().unwrap()];
        if let Some(pin) = expected {
            args.extend(["--expect-source-lock", pin]);
        }
        run(root, &args, code)
    };
    // The pinned release carries its sources even after the original checkout disappears.
    fs::rename(&repos, tmp.0.join("offline")).unwrap();
    for (root, artifact, pin) in [
        (&plain, &v1, None),
        (&plain, &v2, Some(portable.as_str())),
        (&mixed, &v3, Some(local.as_str())),
    ] {
        assert_eq!(
            verify(root, artifact, pin, 0).get("verify")["outcome"],
            "accepted"
        );
    }
    for (root, artifact, pin, reason) in [
        (&mixed, &v1, None, "version 1 certificate does not bind"),
        (
            &plain,
            &v1,
            Some(local.as_str()),
            "does not bind the expected",
        ),
        (&mixed, &v2, None, "project selects source lock"),
        (
            &plain,
            &v2,
            Some(local.as_str()),
            "does not bind the expected",
        ),
        (&plain, &v3, None, "verified in place"),
        (&pinned, &v3, None, "fully pinned root"),
        (
            &mixed,
            &v3,
            Some(portable.as_str()),
            "--expect-source-lock requires",
        ),
    ] {
        let failed = verify(root, artifact, pin, 1);
        let diagnostic = failed.get("diagnostic").to_string();
        assert!(
            diagnostic.contains(reason) && diagnostic.contains("verification step 2"),
            "{diagnostic}"
        );
    }
}
