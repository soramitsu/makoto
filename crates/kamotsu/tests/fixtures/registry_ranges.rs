//! Real Git commits and public Kamotsu commands exercise resolution, locking and replay.
use super::{catalog, commit, common, kamotsu, manifest, ok, repository, Dir, Run};
use serde_json::{json, Value};
use std::fs;
use std::path::{Path, PathBuf};

#[path = "registry_audit.rs"]
mod audit;

#[path = "registry_continuity.rs"]
mod continuity;

#[path = "registry_joint.rs"]
mod joint;

#[path = "registry_resolution.rs"]
mod resolution;

/// Publish a fixture version in the local Git checkout and return its index fields.
fn publish(repos: &Path, name: &str, version: &str, deps: &[(&str, &str)]) -> String {
    let mut text = versioned_manifest(name, version, &[]);
    for (dep, requirement) in deps {
        text.push_str(&format!(
            "{dep} = {{ registry = \"example\", version = \"{requirement}\" }}\n"
        ));
    }
    publish_manifest(repos, name, version, &text)
}

fn versioned_manifest(name: &str, version: &str, paths: &[&str]) -> String {
    manifest(name, paths).replace("version = \"0.1.0\"", &format!("version = \"{version}\""))
}

fn publish_manifest(repos: &Path, name: &str, version: &str, text: &str) -> String {
    let checkout = repos.join(name);
    if !checkout.exists() {
        repository(repos, name, &[]);
    }
    fs::write(checkout.join("Kamotsu.toml"), text).unwrap();
    if name == "leaf" {
        fs::write(
            checkout.join("src/leaf.mkt"),
            "pub fn value() -> u8 { 12 }\n",
        )
        .unwrap();
        fs::write(checkout.join("src/leaf.spec.mkt"), "pub fn value() -> u8 ensures result == 12;\nexample value() == 12;\nexample value() != 11;\n").unwrap();
    }
    commit(&checkout);
    let pins = catalog(repos, &[name]);
    let (_, fields) = pins[name].split_once('\n').unwrap();
    format!("name = \"{name}\"\nversion = \"{version}\"\n{fields}")
}

fn write_index(path: &Path, entries: &[String], reverse: bool) {
    let mut text = String::from("format = 1\nregistry = \"example\"\n");
    let mut records: Vec<_> = entries.iter().collect();
    if reverse {
        records.reverse();
    }
    for entry in records {
        text.push_str("\n[[packages]]\n");
        let mut fields: Vec<_> = entry.lines().collect();
        if reverse {
            fields.reverse();
        }
        for field in fields {
            text.push_str(field);
            text.push('\n');
        }
    }
    fs::write(path, text).unwrap();
}

fn directory(base: &Path, name: &str) -> PathBuf {
    let dir = base.join(name);
    fs::create_dir(&dir).unwrap();
    dir
}

fn digest(control: &Path, index: &Path) -> String {
    ok(
        kamotsu(control, &["registry", "digest", index.to_str().unwrap()]),
        "registry-index",
    )["index_digest"]
        .as_str()
        .unwrap()
        .to_owned()
}

fn fetch(control: &Path, index: &Path, expected: &str) -> Run {
    kamotsu(
        control,
        &[
            "fetch",
            "--root",
            "root",
            "--version",
            "^1",
            "--index",
            index.to_str().unwrap(),
            "--expect-index",
            expected,
        ],
    )
}

fn diamond(repos: &Path) -> Vec<String> {
    vec![
        publish(repos, "root", "1.0.0", &[("left", "*"), ("right", "^1")]),
        publish(repos, "left", "2.0.0", &[("leaf", "^2")]),
        publish(repos, "right", "1.0.0", &[("leaf", ">=1.2, <2")]),
        publish(repos, "leaf", "1.2.0", &[]),
        publish(repos, "leaf", "1.10.0", &[]),
        publish(repos, "leaf", "2.0.0", &[]),
    ]
}

#[test]
fn reordered_index_resolves_to_identical_locks_and_plans() {
    let tmp = Dir::new("registry-order");
    let repos = directory(tmp.path(), "upstream");
    let mut entries = diamond(&repos);
    // left@2 needs leaf@2, while right accepts only leaf@1. The successful
    // resolution must backtrack and choose numeric 1.10.0 ahead of 1.2.0.
    entries.push(publish(&repos, "left", "1.0.0", &[("leaf", "^1")]));
    let first = directory(tmp.path(), "first");
    let other = directory(tmp.path(), "other");
    let index = repos.join("first.toml");
    let reverse = repos.join("reverse.toml");
    write_index(&index, &entries, false);
    write_index(&reverse, &entries, true);
    assert_ne!(fs::read(&index).unwrap(), fs::read(&reverse).unwrap());
    let expected = digest(&first, &index);
    assert_eq!(digest(&other, &reverse), expected);
    let refused = fetch(&first, &index, &format!("sha256:{}", "0".repeat(64)));
    assert_eq!(refused.code, 1, "{}", refused.summary());
    assert!(!first.join("Kamotsu.sources.lock").exists());

    let selected = ok(fetch(&first, &index, &expected), "fetch");
    assert_eq!(selected, ok(fetch(&other, &reverse, &expected), "fetch"));
    assert_eq!(
        selected["registry"]["versions"],
        json!({"root":"1.0.0","left":"1.0.0","right":"1.0.0","leaf":"1.10.0"})
    );
    assert_eq!(
        fs::read(first.join("Kamotsu.sources.lock")).unwrap(),
        fs::read(other.join("Kamotsu.sources.lock")).unwrap()
    );
    let plan = ok(kamotsu(&first, &["plan", "--release"]), "plan");
    let reordered = ok(kamotsu(&other, &["plan", "--release"]), "plan");
    assert_eq!(plan["plan_digest"], reordered["plan_digest"]);
    assert_eq!(plan["packages"].as_array().unwrap().len(), 4);
    assert_eq!(plan["edges"].as_array().unwrap().len(), 4);
    for dir in [&first, &other] {
        let why = ok(kamotsu(dir, &["why", "leaf", "--all-paths"]), "why");
        assert_eq!(why["version"], "1.10.0");
        assert_eq!(
            why["paths"],
            json!([["root", "left", "leaf"], ["root", "right", "leaf"]])
        );
        let leaf_edges: Vec<_> = why["edges"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|e| e["to"] == "leaf")
            .collect();
        assert_eq!(leaf_edges.len(), 2);
        assert!(leaf_edges
            .iter()
            .any(|e| e["from"] == "left" && e["requested"] == "^1"));
        assert!(leaf_edges
            .iter()
            .any(|e| e["from"] == "right" && e["requested"] == ">=1.2, <2"));
    }
    // Source loading, release, and verification work after all indexes and origins go away.
    fs::remove_dir_all(&repos).unwrap();
    let bundle = tmp.path().join("movable");
    ok(
        kamotsu(&first, &["bundle", "export", bundle.to_str().unwrap()]),
        "source-bundle",
    );
    let release = ok(
        common::kamotsu_without_lean(&first, &["build", "--release", "--unreviewed", "--native-proofs"]),
        "release",
    );
    assert!(release["obligations"].as_u64().unwrap() > 0);
    let moved = tmp.path().join("published");
    fs::rename(first.join("target/release").canonicalize().unwrap(), &moved).unwrap();
    fs::remove_dir_all(first).unwrap();
    fs::remove_dir_all(other).unwrap();
    let verifier = directory(tmp.path(), "empty");
    let lock = selected["source_lock"].as_str().unwrap();
    let offline = |args: &[&str]| {
        common::kamotsu_env(
            &verifier,
            args,
            &[
                ("PATH", verifier.to_str().unwrap()),
                ("ELAN_HOME", verifier.to_str().unwrap()),
            ],
        )
    };
    let checked = ok(
        offline(&[
            "bundle",
            "verify",
            bundle.to_str().unwrap(),
            "--expect-source-lock",
            lock,
        ]),
        "source-bundle-check",
    );
    assert_eq!(checked["packages"], 4);
    let cert = moved.join("root.ofuda");
    let artifact = moved.join("root");
    let verify = ok(
        offline(&[
            "verify", "--unreviewed",
            cert.to_str().unwrap(),
            artifact.to_str().unwrap(),
            "--expect-source-lock",
            lock,
        ]),
        "verify",
    );
    assert_eq!(verify["outcome"], "accepted");

    // A range still admitting the selected version must also match the pinned manifest.
    let mapping = bundle.join("Kamotsu.sources.lock");
    let intact = fs::read_to_string(&mapping).unwrap();
    let modified = intact.replace(">=1.2, <2", ">=1.0, <2");
    assert_ne!(intact, modified);
    fs::write(mapping, modified).unwrap();
    let refused = offline(&["bundle", "verify", bundle.to_str().unwrap()]);
    assert_eq!(refused.code, 1, "{}", refused.summary());
    assert!(
        refused.summary().contains("Kamotsu.toml"),
        "{}",
        refused.summary()
    );
}

#[test]
fn conflicting_diamond_explains_both_declaring_paths_and_ranges() {
    let tmp = Dir::new("registry-conflict");
    let repos = directory(tmp.path(), "upstream");
    let control = directory(tmp.path(), "consumer");
    let entries = diamond(&repos);
    let mut diagnostics = Vec::new();
    for reverse in [false, true] {
        let path = repos.join("index.toml");
        write_index(&path, &entries, reverse);
        let run = fetch(&control, &path, &digest(&control, &path));
        assert_eq!(run.code, 1, "{}", run.summary());
        let errors = run.messages_of("K0003").join("\n");
        for (parent, version, requirement) in
            [("left", "2.0.0", "^2"), ("right", "1.0.0", ">=1.2, <2")]
        {
            let route = format!("root@1.0.0 -> {parent}@{version}");
            let field = format!("{parent}/Kamotsu.toml [dependencies.leaf]");
            assert!(
                errors.lines().any(|line| line.contains(&route)
                    && line.contains(&field)
                    && line.contains(requirement)),
                "{errors}"
            );
        }
        assert!(!control.join("Kamotsu.sources.lock").exists());
        diagnostics.push(errors);
    }
    assert_eq!(diagnostics[0], diagnostics[1]);
}

#[test]
fn targeted_update_preserves_unrelated_versions_and_rejects_stale_review() {
    let tmp = Dir::new("registry-update");
    let repos = directory(tmp.path(), "upstream");
    let control = directory(tmp.path(), "consumer");
    let mut entries = vec![
        publish(&repos, "root", "1.0.0", &[("leaf", "^1"), ("stable", "^1")]),
        publish(&repos, "leaf", "1.2.0", &[]),
        publish(&repos, "stable", "1.0.0", &[]),
    ];
    let index = repos.join("index.toml");
    write_index(&index, &entries, false);
    let before = digest(&control, &index);
    ok(fetch(&control, &index, &before), "fetch");
    let lock = control.join("Kamotsu.sources.lock");
    let original = fs::read(&lock).unwrap();
    entries.push(publish(&repos, "stable", "1.1.0", &[]));
    entries.push(publish(&repos, "leaf", "1.10.0", &[]));
    write_index(&index, &entries, true);
    let after = digest(&control, &index);
    assert_ne!(after, before);
    let update = |package: &str, mode: &[&str]| {
        let mut args = vec![
            "update",
            package,
            "--index",
            index.to_str().unwrap(),
            "--expect-index",
            &after,
        ];
        args.extend_from_slice(mode);
        kamotsu(&control, &args)
    };
    let preview = |package| ok(update(package, &["--preview"]), "update");
    let apply = |package, proposal: &Value| {
        update(
            package,
            &["--apply", proposal["proposal_digest"].as_str().unwrap()],
        )
    };
    let leaf = preview("leaf");
    assert_eq!(leaf["starting_index"], before);
    assert_eq!(leaf["proposed_index"], after);
    assert_eq!(
        leaf["versions"],
        json!([{"package":"leaf","old":"1.2.0","new":"1.10.0"}])
    );
    assert_eq!(fs::read(&lock).unwrap(), original);
    let stable = preview("stable");
    ok(apply("stable", &stable), "update");
    let intermediate = fs::read(&lock).unwrap();
    assert_ne!(intermediate, original);
    let stale = apply("leaf", &leaf);
    assert_eq!(stale.code, 1, "{}", stale.summary());
    assert!(stale.summary().contains("proposal"), "{}", stale.summary());
    assert_eq!(fs::read(&lock).unwrap(), intermediate);
    let reviewed = preview("leaf");
    ok(apply("leaf", &reviewed), "update");
    let frozen = ok(kamotsu(&control, &["fetch"]), "fetch");
    assert_eq!(frozen["registry"]["index_digest"], after);
    assert_eq!(
        frozen["registry"]["versions"],
        json!({"root":"1.0.0","leaf":"1.10.0","stable":"1.1.0"})
    );
}
