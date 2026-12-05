use super::{digest, directory, fetch, kamotsu, ok, publish, write_index, Dir};
use serde_json::json;
use std::fs;

#[test]
fn a_reviewed_extension_adds_releases_and_updates_metadata_in_either_order() {
    let scratch = Dir::new("registry-extension");
    let repos = directory(scratch.path(), "upstream");
    let control = directory(scratch.path(), "consumer");
    let old = repos.join("old.toml");
    let new = repos.join("new.toml");
    let root = publish(&repos, "root", "1.0.0", &[("leaf", "^1")]);
    let leaf = publish(&repos, "leaf", "1.0.0", &[]);
    let added = publish(&repos, "leaf", "1.1.0", &[]);
    let old_entries = [root.clone(), leaf.clone()];
    let new_entries = [
        root,
        format!("{leaf}yanked = true\nadvisory = \"upgrade\"\n"),
        added,
    ];
    write_index(&old, &old_entries, false);
    ok(fetch(&control, &old, &digest(&control, &old)), "fetch");
    let lock = control.join("Kamotsu.sources.lock");
    let starting = fs::read(&lock).unwrap();
    let mut diffs = Vec::new();
    for reverse in [false, true] {
        write_index(&old, &old_entries, reverse);
        write_index(&new, &new_entries, !reverse);
        let result = ok(
            kamotsu(
                &control,
                &[
                    "registry",
                    "diff",
                    old.to_str().unwrap(),
                    new.to_str().unwrap(),
                ],
            ),
            "registry-diff",
        );
        assert_eq!(result["extends"], true);
        let changes = result["changes"].as_array().unwrap();
        assert_eq!(changes.len(), 2);
        let metadata = changes.iter().find(|c| c["kind"] == "metadata").unwrap();
        assert_eq!(metadata["version"], "1.0.0");
        assert_eq!(metadata["old"]["yanked"], false);
        assert_eq!(metadata["new"]["yanked"], true);
        assert!(metadata["old"]["advisory"].is_null());
        assert_eq!(metadata["new"]["advisory"], "upgrade");
        let addition = changes.iter().find(|c| c["kind"] == "added").unwrap();
        assert_eq!(addition["version"], "1.1.0");
        assert_eq!(
            addition["new"]["pin"]["url"],
            "https://github.com/example/leaf.git"
        );
        diffs.push(result);
        let expected = digest(&control, &new);
        let index_args = [
            "--index",
            new.to_str().unwrap(),
            "--expect-index",
            &expected,
        ];
        let mut previews = vec![];
        for full_history in [false, true] {
            let mut flags = index_args.to_vec();
            if full_history {
                flags.extend(["--previous-index", old.to_str().unwrap()]);
            }
            let coverage = json!({"locked_records":2, "full_history":full_history});
            let fetch_args = [&["fetch"][..], &flags].concat();
            let verified = ok(kamotsu(&control, &fetch_args), "fetch");
            assert_eq!(verified["registry"]["versions"]["leaf"], "1.0.0");
            assert_eq!(verified["registry_coverage"], coverage);
            let preview = ok(
                kamotsu(
                    &control,
                    &[&["update", "leaf", "--preview"][..], &flags].concat(),
                ),
                "update",
            );
            assert_eq!(preview["registry_coverage"], coverage);
            previews.push(preview["proposal_digest"].clone());
            let run = kamotsu(
                &control,
                &[&fetch_args[..], &["--message-format", "human"]].concat(),
            );
            assert_eq!(run.code, 0, "{}", run.summary());
            let text = String::from_utf8(run.stdout).unwrap();
            assert!(text.contains("Checked 2 locked records"), "{text}");
            let scope = if full_history {
                "full history was checked"
            } else {
                "history of unselected versions was not checked"
            };
            assert!(text.contains(scope), "{text}");
        }
        assert_ne!(
            previews[0], previews[1],
            "a proposal covers its continuity check"
        );
        assert_eq!(fs::read(&lock).unwrap(), starting);
    }
    assert_eq!(diffs[0], diffs[1]);
    let run = kamotsu(
        &control,
        &[
            "registry",
            "diff",
            old.to_str().unwrap(),
            new.to_str().unwrap(),
            "--message-format",
            "human",
        ],
    );
    assert_eq!(run.code, 0, "{}", run.summary());
    let text = String::from_utf8(run.stdout).unwrap();
    for expected in ["added leaf@1.1.0", "leaf@1.0.0", "yanked", "upgrade"] {
        assert!(text.contains(expected), "{text}");
    }
}

#[test]
fn previous_snapshot_checks_an_unselected_update_target_before_acquisition() {
    let scratch = Dir::new("previous-index");
    let repos = directory(scratch.path(), "upstream");
    let control = directory(scratch.path(), "consumer");
    let old = repos.join("old.toml");
    let new = repos.join("next.toml");
    let root = publish(&repos, "root", "1.0.0", &[("leaf", "*")]);
    let v1 = publish(&repos, "leaf", "1.0.0", &[]);
    let v2 = publish(&repos, "leaf", "2.0.0", &[]);
    let record: toml::Value = v2.parse().unwrap();
    let rewritten = v2.replace(record["sha256"].as_str().unwrap(), &"b".repeat(64));
    let old_entries = [root.clone(), v1.clone(), format!("{v2}yanked = true\n")];
    let new_entries = [root, v1, rewritten];
    write_index(&old, &old_entries, false);
    let initial = ok(fetch(&control, &old, &digest(&control, &old)), "fetch");
    assert_eq!(initial["registry"]["versions"]["leaf"], "1.0.0");
    let lock = control.join("Kamotsu.sources.lock");
    let starting = fs::read(&lock).unwrap();
    let objects = control.join("objects");
    fs::rename(&objects, control.join("saved-objects")).unwrap();
    for reverse in [false, true] {
        write_index(&old, &old_entries, reverse);
        write_index(&new, &new_entries, !reverse);
        let old_path = old.to_str().unwrap();
        let new_path = new.to_str().unwrap();
        let expected = digest(&control, &new);
        let diff = kamotsu(&control, &["registry", "diff", old_path, new_path]);
        let diff = diff.record("registry-diff").expect("record-by-record diff");
        assert_eq!(diff["changes"][0]["package"], "leaf");
        assert_eq!(diff["changes"][0]["version"], "2.0.0");
        for action in [
            &["fetch"][..],
            &["update", "leaf", "--preview"],
            &["update", "leaf", "--apply", &expected],
        ] {
            let args = [
                action,
                &[
                    "--index",
                    new_path,
                    "--expect-index",
                    &expected,
                    "--previous-index",
                ],
            ]
            .concat();
            let rewrite = kamotsu(&control, &[&args[..], &[old_path]].concat());
            assert_eq!(rewrite.code, 1, "{}", rewrite.summary());
            assert_eq!(rewrite.record("registry-diff"), Some(diff));
            assert_eq!(fs::read(&lock).unwrap(), starting);
            assert!(!objects.exists(), "a rewrite started acquisition");

            let wrong = kamotsu(&control, &[&args[..], &[new_path]].concat());
            assert_eq!(wrong.code, 1, "{}", wrong.summary());
            assert!(
                wrong
                    .messages_of("K0003")
                    .join("\n")
                    .contains("not the snapshot this lock was resolved against"),
                "{}",
                wrong.summary()
            );
            assert_eq!(fs::read(&lock).unwrap(), starting);
            assert!(
                !objects.exists(),
                "a mismatched previous digest started acquisition"
            );
        }
    }
}

#[test]
fn rewritten_records_are_refused_in_diff_fetch_preview_and_apply_before_acquisition() {
    let scratch = Dir::new("registry-rewrites");
    let repos = directory(scratch.path(), "upstream");
    let control = directory(scratch.path(), "consumer");
    let old = repos.join("old.toml");
    let new = repos.join("new.toml");
    let old_path = old.to_str().unwrap();
    let new_path = new.to_str().unwrap();
    let root = publish(&repos, "root", "1.0.0", &[("leaf", "^1")]);
    let leaf = publish(&repos, "leaf", "1.0.0", &[]);
    let old_entries = [root.clone(), leaf.clone()];
    let record: toml::Value = leaf.parse().unwrap();
    write_index(&old, &old_entries, false);
    ok(fetch(&control, &old, &digest(&control, &old)), "fetch");
    let lock = control.join("Kamotsu.sources.lock");
    let starting = fs::read(&lock).unwrap();
    // An acquisition from the available checkout would recreate this directory.
    let objects = control.join("objects");
    fs::rename(&objects, control.join("saved-objects")).unwrap();
    for (field, replacement) in [
        ("revision", Some("a".repeat(40))),
        ("sha256", Some("b".repeat(64))),
        (
            "url",
            Some("https://github.com/elsewhere/leaf.git".to_owned()),
        ),
        ("revision", None),
    ] {
        let original = record[field].as_str().unwrap();
        let mut entries = vec![root.clone()];
        if let Some(replacement) = &replacement {
            entries.push(leaf.replace(original, replacement));
        }
        let mut diffs = Vec::new();
        for reverse in [false, true] {
            write_index(&old, &old_entries, reverse);
            write_index(&new, &entries, !reverse);
            let run = kamotsu(&control, &["registry", "diff", old_path, new_path]);
            assert_eq!(run.code, 1, "{}", run.summary());
            let result = run.record("registry-diff").expect("registry-diff");
            assert_eq!(result["extends"], false);
            let changes = result["changes"].as_array().unwrap();
            assert_eq!(changes.len(), 1);
            let change = &changes[0];
            assert_eq!(change["package"], "leaf");
            assert_eq!(change["version"], "1.0.0");
            assert_eq!(change["old"]["pin"][field], original);
            if let Some(replacement) = &replacement {
                assert_eq!(change["kind"], "rewritten");
                assert_eq!(change["new"]["pin"][field], json!(replacement));
            } else {
                assert_eq!(change["kind"], "removed");
                assert_eq!(change["new"], json!(null));
            }
            diffs.push(result.clone());
            let expected = digest(&control, &new);
            let update = [
                "update",
                "leaf",
                "--index",
                new_path,
                "--expect-index",
                &expected,
            ];
            for run in [
                fetch(&control, &new, &expected),
                kamotsu(&control, &[&update[..], &["--preview"]].concat()),
                kamotsu(&control, &[&update[..], &["--apply", &expected]].concat()),
            ] {
                assert_eq!(run.code, 1, "{}", run.summary());
                let error = run.messages_of("K0003").join("\n");
                for needle in [
                    "leaf@1.0.0",
                    original,
                    replacement.as_deref().unwrap_or("absent"),
                ] {
                    assert!(error.contains(needle), "{needle} missing: {error}");
                }
                assert!(
                    !objects.exists(),
                    "acquisition began before checking continuity"
                );
                assert_eq!(fs::read(&lock).unwrap(), starting);
            }
        }
        assert_eq!(diffs[0], diffs[1]);
    }
}

#[test]
fn an_advisory_requires_text_and_binds_the_order_independent_index_digest() {
    let scratch = Dir::new("registry-advisory-digest");
    let path = scratch.path().join("index.toml");
    // Published in the toolchain reference before advisory fields were introduced.
    let record = "name = \"sha2\"\nversion = \"0.1.0\"\nurl = \"https://github.com/soramitsu/makoto-sha2.git\"\nrevision = \"b6d8dbc248bc61a219b3a70238fa664677696983\"\nsha256 = \"cca5848df52dfe334ee01713e741722006c0d11e9e96728f06701b9694830235\"\n";
    write_index(&path, &[record.to_owned()], false);
    assert_eq!(
        digest(scratch.path(), &path),
        "sha256:e52045db17fb94d2ed3139f9921cc54080ca527006e03b1777ac0ac6bdacdf2e"
    );
    let other = record.replace("0.1.0", "0.2.0");
    write_index(&path, &[record.to_owned(), other.clone()], false);
    let clean = digest(scratch.path(), &path);
    let entries = [format!("{record}advisory = \"upgrade now\"\n"), other];
    write_index(&path, &entries, false);
    let advised = digest(scratch.path(), &path);
    assert_ne!(clean, advised);
    write_index(&path, &entries, true);
    assert_eq!(advised, digest(scratch.path(), &path));
    for blank in ["", "   "] {
        write_index(&path, &[format!("{record}advisory = \"{blank}\"\n")], false);
        let rejected = kamotsu(
            scratch.path(),
            &["registry", "digest", path.to_str().unwrap()],
        );
        assert_eq!(rejected.code, 1, "{}", rejected.summary());
        let error = rejected.messages_of("K0003").join("\n");
        assert!(
            error.contains("sha2@0.1.0") && error.contains("empty advisory"),
            "{error}"
        );
    }
}

#[test]
fn removing_every_release_reports_every_old_pin() {
    let scratch = Dir::new("registry-removed");
    let repos = directory(scratch.path(), "upstream");
    let old = repos.join("old.toml");
    let empty = repos.join("empty.toml");
    let records = [
        publish(&repos, "root", "1.0.0", &[("leaf", "^1")]),
        publish(&repos, "leaf", "1.0.0", &[]),
    ];
    write_index(&empty, &[], false);
    for reverse in [false, true] {
        write_index(&old, &records, reverse);
        let run = kamotsu(
            scratch.path(),
            &[
                "registry",
                "diff",
                old.to_str().unwrap(),
                empty.to_str().unwrap(),
            ],
        );
        assert_eq!(run.code, 1, "{}", run.summary());
        let diff = run.record("registry-diff").expect("registry-diff");
        let changes = diff["changes"].as_array().unwrap();
        assert_eq!(changes.len(), 2);
        for (name, change) in ["leaf", "root"].iter().zip(changes) {
            assert_eq!(change["package"], *name);
            assert_eq!(change["kind"], "removed");
            assert_eq!(change["old"]["version"], "1.0.0");
            assert!(change["new"].is_null());
        }
    }
    let run = kamotsu(
        scratch.path(),
        &[
            "registry",
            "diff",
            old.to_str().unwrap(),
            empty.to_str().unwrap(),
            "--message-format",
            "human",
        ],
    );
    assert_eq!(run.code, 1, "{}", run.summary());
    let text = String::from_utf8(run.stdout).unwrap();
    for expected in ["removed leaf@1.0.0", "removed root@1.0.0", "new: absent"] {
        assert!(text.contains(expected), "{text}");
    }
}

#[test]
fn a_name_keeps_its_origin_across_versions_and_within_each_snapshot() {
    let scratch = Dir::new("registry-origins");
    let repos = directory(scratch.path(), "upstream");
    let control = directory(scratch.path(), "consumer");
    let old = repos.join("old.toml");
    let new = repos.join("next.toml");
    let diff = [
        "registry",
        "diff",
        old.to_str().unwrap(),
        new.to_str().unwrap(),
    ];
    let root = publish(&repos, "root", "1.0.0", &[("leaf", "*")]);
    let v1 = publish(&repos, "leaf", "1.0.0", &[]);
    let old_origin = "https://github.com/example/leaf.git";
    let new_origin = "https://github.com/elsewhere/leaf.git";
    let v2 = publish(&repos, "leaf", "2.0.0", &[]).replace(old_origin, new_origin);
    let first = [root.clone(), v1.clone()];
    let next = [root.clone(), v2.clone()];
    let mixed = [root, v1, v2];
    write_index(&old, &first, false);
    ok(fetch(&control, &old, &digest(&control, &old)), "fetch");

    let mut invalid = Vec::new();
    let mut changes = Vec::new();
    for reverse in [false, true] {
        write_index(&old, &first, reverse);
        write_index(&new, &next, !reverse);
        let run = kamotsu(&control, &diff);
        assert_eq!(run.code, 1, "{}", run.summary());
        let report = run.record("registry-diff").expect("registry-diff");
        let records = report["changes"].as_array().unwrap();
        assert_eq!(records.len(), 2);
        assert_eq!(records[0]["kind"], "removed");
        assert_eq!(records[0]["version"], "1.0.0");
        assert_eq!(records[1]["kind"], "moved");
        assert_eq!(records[1]["version"], "2.0.0");
        assert_eq!(records[1]["old_origin"], old_origin);
        assert_eq!(records[1]["new_origin"], new_origin);
        changes.push(report.clone());
        let run = fetch(&control, &new, &digest(&control, &new));
        assert_eq!(run.code, 1, "{}", run.summary());
        let error = run.messages_of("K0003").join("\n");
        for piece in ["leaf@1.0.0", old_origin, "absent", new_origin] {
            assert!(error.contains(piece), "{error}");
        }
        write_index(&new, &mixed, !reverse);
        let run = kamotsu(&control, &diff);
        assert_eq!(run.code, 1, "{}", run.summary());
        let error = run.messages_of("K0003").join("\n");
        for (version, origin) in [("1.0.0", old_origin), ("2.0.0", new_origin)] {
            assert!(
                error.contains(&format!("leaf@{version} uses {origin}")),
                "{error}"
            );
        }
        invalid.push(error);
    }
    assert_eq!(invalid[0], invalid[1]);
    assert_eq!(changes[0], changes[1]);
}
