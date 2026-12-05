//! Version freedom and candidate admissibility at the public registry entry points.
use super::*;

fn publish_paths(repos: &Path, name: &str, paths: &[&str]) -> String {
    publish_manifest(
        repos,
        name,
        "1.0.0",
        &versioned_manifest(name, "1.0.0", paths),
    )
}

fn fetch_index(control: &Path, index: &Path, entries: &[String], reverse: bool) -> Run {
    write_index(index, entries, reverse);
    fetch(control, index, &digest(control, index))
}

fn indexed(control: &Path, index: &Path, command: &[&str], extra: &[&str]) -> Run {
    let expected = digest(control, index);
    let mut args = command.to_vec();
    args.extend([
        "--index",
        index.to_str().unwrap(),
        "--expect-index",
        &expected,
    ]);
    args.extend_from_slice(extra);
    kamotsu(control, &args)
}

const FETCH: &[&str] = &["fetch", "--root", "root", "--version", "^1"];

fn refusal(run: Run) -> String {
    assert_eq!(run.code, 1, "{}", run.summary());
    run.messages_of("K0003").join("\n")
}

#[test]
fn unbound_paths_report_their_declarations_even_with_one_eligible_release() {
    let tmp = Dir::new("registry-unranged-path");
    let repos = directory(tmp.path(), "upstream");
    let entries = [
        publish(
            &repos,
            "root",
            "1.0.0",
            &[("bridge", "^1"), ("other", "^1")],
        ),
        publish_paths(&repos, "bridge", &["leaf"]),
        publish_paths(&repos, "other", &["leaf"]),
        publish(&repos, "leaf", "1.0.0", &[]),
        publish(&repos, "leaf", "2.0.0", &[]),
    ];
    // The reachable declaring manifests suffice for this refusal. Acquiring
    // either leaf version would fail offline, and must not be attempted.
    fs::rename(repos.join("leaf"), repos.join("unavailable")).unwrap();
    let control = directory(tmp.path(), "consumer");
    for (len, eligible) in [(4, "[1.0.0]"), (5, "[2.0.0, 1.0.0]")] {
        let mut diagnostics = Vec::new();
        for reverse in [false, true] {
            let message = refusal(fetch_index(
                &control,
                &repos.join("index.toml"),
                &entries[..len],
                reverse,
            ));
            for expected in [
                "unranged path dependency leaf",
                &format!("eligible versions: {eligible}"),
                "root@1.0.0 -> bridge@1.0.0: bridge/Kamotsu.toml [dependencies.leaf] requires path \"../leaf\"",
                "root@1.0.0 -> other@1.0.0: other/Kamotsu.toml [dependencies.leaf] requires path \"../leaf\"",
                "--pin leaf=VERSION",
                "declare a registry requirement for leaf in the root manifest",
            ] {
                assert!(message.contains(expected), "{message}");
            }
            assert!(!control.join("Kamotsu.sources.lock").exists());
            diagnostics.push(message);
        }
        assert_eq!(diagnostics[0], diagnostics[1]);
    }
    // A sibling may itself be unavailable while gathering declarations. Its
    // acquisition failure must preserve the already discovered binding error.
    fs::rename(repos.join("other"), repos.join("missing-other")).unwrap();
    for reverse in [false, true] {
        let message = refusal(fetch_index(
            &control,
            &repos.join("index.toml"),
            &entries,
            reverse,
        ));
        for expected in [
            "--pin leaf=VERSION",
            "bridge/Kamotsu.toml",
            "other@1.0.0",
            "must be acquired",
        ] {
            assert!(message.contains(expected), "{message}");
        }
        assert!(!control.join("Kamotsu.sources.lock").exists());
    }
}

#[test]
fn explicitly_pinned_path_replays_after_a_yank_and_needs_a_pin_to_update() {
    let tmp = Dir::new("registry-held-path");
    let repos = directory(tmp.path(), "upstream");
    let mut entries = vec![
        publish_paths(&repos, "root", &["leaf"]),
        publish(&repos, "leaf", "1.0.0", &[]),
        publish(&repos, "leaf", "2.0.0", &[]),
    ];
    let first = entries.clone();
    entries[1].push_str("yanked = true\n");
    entries.push(publish(&repos, "leaf", "3.0.0", &[]));
    let index = repos.join("index.toml");
    for reverse in [false, true] {
        let control = directory(tmp.path(), &format!("consumer-{reverse}"));
        write_index(&index, &first, reverse);
        let fetched = ok(
            indexed(
                &control,
                &index,
                FETCH,
                &["--pin", "leaf=1.0.0", "--pin", "root=1.0.0"],
            ),
            "fetch",
        );
        let versions = &fetched["registry"]["versions"];
        assert_eq!(versions["leaf"], "1.0.0");
        let lock = control.join("Kamotsu.sources.lock");
        let original = fs::read(&lock).unwrap();
        assert_eq!(
            ok(kamotsu(&control, &["fetch"]), "fetch")["registry"]["versions"],
            *versions
        );
        assert_eq!(fs::read(&lock).unwrap(), original);
        let recorded: toml::Value =
            toml::from_str(std::str::from_utf8(&original).unwrap()).unwrap();
        assert_eq!(recorded["edges"]["root"]["leaf"].as_str(), Some("../leaf"));
        for (args, kind) in [(&["plan"][..], "plan"), (&["why", "leaf"][..], "why")] {
            let report = ok(kamotsu(&control, args), kind);
            let edge = &report["edges"][0];
            assert_eq!(edge["field"], "dependencies.leaf.path");
            assert_eq!(edge["requested"], "../leaf");
        }
        assert_eq!(
            ok(fetch_index(&control, &index, &entries, reverse), "fetch")["registry"]["versions"],
            *versions
        );
        let root = ok(
            indexed(&control, &index, &["update", "root"], &["--preview"]),
            "update",
        );
        assert_eq!(root["versions"], json!([]));
        let update = |extra: &[&str]| indexed(&control, &index, &["update", "leaf"], extra);
        let unheld = refusal(update(&["--preview"]));
        assert!(
            unheld.contains("unranged path dependency leaf")
                && unheld.contains("--pin leaf=VERSION"),
            "{unheld}"
        );
        for invalid in ["leaf=2.0.0", "unused=1.0.0"] {
            let message = refusal(indexed(&control, &index, FETCH, &["--pin", invalid]));
            assert!(message.contains(invalid), "{message}");
        }
        let preview = ok(update(&["--preview", "--pin", "leaf=2.0.0"]), "update");
        assert_eq!(
            preview["versions"],
            json!([{"package":"leaf","old":"1.0.0","new":"2.0.0"}])
        );
        assert_eq!(fs::read(&lock).unwrap(), original);
        ok(
            update(&[
                "--pin",
                "leaf=2.0.0",
                "--apply",
                preview["proposal_digest"].as_str().unwrap(),
            ]),
            "update",
        );
        assert_eq!(
            ok(kamotsu(&control, &["fetch"]), "fetch")["registry"]["versions"]["leaf"],
            "2.0.0"
        );
    }
}

#[test]
fn non_root_range_does_not_bind_a_path_and_root_range_does() {
    let tmp = Dir::new("registry-path-and-range");
    let repos = directory(tmp.path(), "upstream");
    let root = publish(&repos, "root", "1.0.0", &[("bridge", "^1"), ("zed", "^1")]);
    let root_binding = publish(
        &repos,
        "root",
        "1.1.0",
        &[("bridge", "^1"), ("zed", "^1"), ("leaf", "^1")],
    );
    let entries = [
        root,
        publish_paths(&repos, "bridge", &["leaf"]),
        publish(&repos, "zed", "1.0.0", &[("leaf", "*")]),
        publish(&repos, "leaf", "1.0.0", &[]),
        publish(&repos, "leaf", "2.0.0", &[]),
        root_binding,
        publish(&repos, "orphan", "1.0.0", &[]),
    ];
    let index = repos.join("index.toml");
    for reverse in [false, true] {
        let control = directory(tmp.path(), &format!("consumer-{reverse}"));
        let message = refusal(fetch_index(&control, &index, &entries[..5], reverse));
        assert!(
            message.contains("unranged path dependency leaf")
                && message.contains("zed/Kamotsu.toml"),
            "{message}"
        );
        assert!(!control.join("Kamotsu.sources.lock").exists());
        write_index(&index, &entries, reverse);
        for pin in ["leaf=2.0.0", "leaf=9.0.0", "orphan=1.0.0"] {
            let message = refusal(indexed(
                &control,
                &index,
                FETCH,
                &["--pin", "root=1.1.0", "--pin", pin],
            ));
            assert!(message.contains(pin), "{message}");
            if pin.starts_with("leaf") {
                assert!(
                    message.contains("root/Kamotsu.toml [dependencies.leaf] requires version"),
                    "{message}"
                );
            }
            assert!(!control.join("Kamotsu.sources.lock").exists());
        }
        let selected = ok(fetch_index(&control, &index, &entries, reverse), "fetch");
        assert_eq!(selected["registry"]["versions"]["leaf"], "1.0.0");
    }
}

#[test]
fn update_cannot_backtrack_to_avoid_an_unbound_path_on_its_newest_release() {
    let tmp = Dir::new("registry-unbound-update");
    let repos = directory(tmp.path(), "upstream");
    let entries = [
        publish(&repos, "root", "1.0.0", &[("a", "*")]),
        publish(&repos, "a", "1.0.0", &[]),
        publish_manifest(
            &repos,
            "a",
            "2.0.0",
            &versioned_manifest("a", "2.0.0", &["leaf"]),
        ),
        publish(&repos, "leaf", "1.0.0", &[]),
    ];
    let index = repos.join("index.toml");
    for reverse in [false, true] {
        let control = directory(tmp.path(), &format!("consumer-{reverse}"));
        ok(
            fetch_index(&control, &index, &entries[..2], reverse),
            "fetch",
        );
        let lock = control.join("Kamotsu.sources.lock");
        let original = fs::read(&lock).unwrap();
        write_index(&index, &entries, reverse);
        let message = refusal(indexed(&control, &index, &["update", "a"], &["--preview"]));
        assert!(
            message.contains("unranged path dependency leaf")
                && message.contains("root@1.0.0 -> a@2.0.0"),
            "{message}"
        );
        assert_eq!(fs::read(lock).unwrap(), original);
    }
}

fn foreign(repos: &Path, version: &str, toolchain: &str) -> String {
    let text = versioned_manifest("leaf", version, &[])
        .replace("makoto = \"0.1.0\"", &format!("makoto = \"{toolchain}\""));
    publish_manifest(repos, "leaf", version, &text)
}

#[test]
fn foreign_toolchains_backtrack_and_an_unsatisfied_range_lists_every_rejection() {
    let tmp = Dir::new("registry-toolchain-backtrack");
    let repos = directory(tmp.path(), "upstream");
    let entries = [
        publish(&repos, "root", "1.0.0", &[("leaf", "^1")]),
        foreign(&repos, "1.2.0", "2.0.0"),
        foreign(&repos, "1.1.0", "3.0.0"),
        publish(&repos, "leaf", "1.0.0", &[]),
    ];
    let mut previews = Vec::new();
    for reverse in [false, true] {
        let index = repos.join("index.toml");
        let control = directory(tmp.path(), &format!("consumer-{reverse}"));
        let run = fetch_index(&control, &index, &entries[..3], reverse);
        assert_eq!(run.code, 1, "{}", run.summary());
        let message = run.messages_of("K0003").join("\n");
        for (package, reason) in [
            ("leaf@1.2.0", "toolchain 2.0.0"),
            ("leaf@1.1.0", "toolchain 3.0.0"),
        ] {
            assert!(
                message
                    .lines()
                    .any(|line| line.contains(package) && line.contains(reason)),
                "{message}"
            );
        }
        assert!(!control.join("Kamotsu.sources.lock").exists());
        let selected = ok(fetch_index(&control, &index, &entries, reverse), "fetch");
        assert_eq!(selected["registry"]["versions"]["leaf"], "1.0.0");
        let bypassed = selected["bypassed"].as_array().unwrap();
        assert_eq!(bypassed.len(), 2);
        for (b, version, reason) in [
            (&bypassed[0], "1.1.0", "toolchain 3.0.0"),
            (&bypassed[1], "1.2.0", "toolchain 2.0.0"),
        ] {
            assert_eq!(b["name"], "leaf");
            assert_eq!(b["version"], version);
            assert!(b["reason"].as_str().unwrap().contains(reason));
        }
        let second = directory(tmp.path(), &format!("human-{reverse}"));
        for output in [
            indexed(&second, &index, FETCH, &["--message-format", "human"]),
            indexed(
                &control,
                &index,
                &["update", "leaf", "--preview"],
                &["--message-format", "human"],
            ),
        ] {
            assert_eq!(output.code, 0, "{}", output.summary());
            let text = String::from_utf8(output.stdout).unwrap();
            for b in bypassed {
                let expected = format!(
                    "bypassed leaf@{}: {}",
                    b["version"].as_str().unwrap(),
                    b["reason"].as_str().unwrap()
                );
                assert_eq!(
                    text.lines().filter(|l| l.trim() == expected).count(),
                    1,
                    "{text}"
                );
            }
        }
        let mut preview = ok(
            indexed(&control, &index, &["update", "leaf", "--preview"], &[]),
            "update",
        );
        assert_eq!(preview["bypassed"], selected["bypassed"]);
        let review = preview.as_object_mut().unwrap();
        let proposal = review.remove("proposal_digest").unwrap();
        review.remove("schema");
        review.remove("kind");
        review.remove("applied");
        let canonical =
            makoto_base::to_canonical(&json!(["makoto.source-update.v1", review])).unwrap();
        assert_eq!(
            proposal,
            makoto_base::digest(makoto_base::DigestKind::Source, canonical.as_bytes()).to_string()
        );
        previews.push(preview);
    }
    assert_eq!(previews[0], previews[1]);
}

#[test]
fn a_module_claim_on_a_later_branch_can_change_an_earlier_choice() {
    let tmp = Dir::new("registry-module-backtrack");
    let repos = directory(tmp.path(), "upstream");
    let root = publish(&repos, "root", "1.0.0", &[("client", "*"), ("shared", "*")]);
    let old = publish(&repos, "client", "1.0.0", &[]);
    let text = versioned_manifest("client", "2.0.0", &[])
        .replace("modules = [\"client\"]", "modules = [\"shared\"]");
    fs::rename(
        repos.join("client/src/client.mkt"),
        repos.join("client/src/shared.mkt"),
    )
    .unwrap();
    let newest = publish_manifest(&repos, "client", "2.0.0", &text);
    let entries = [root, newest, publish(&repos, "shared", "1.0.0", &[]), old];
    for reverse in [false, true] {
        let index = repos.join("index.toml");
        let control = directory(tmp.path(), &format!("consumer-{reverse}"));
        let run = fetch_index(&control, &index, &entries[..3], reverse);
        assert_eq!(run.code, 1, "{}", run.summary());
        let message = run.messages_of("K0003").join("\n");
        for expected in ["client@2.0.0", "shared@1.0.0", "module `shared`"] {
            assert!(message.contains(expected), "{message}");
        }
        let selected = ok(fetch_index(&control, &index, &entries, reverse), "fetch");
        assert_eq!(selected["registry"]["versions"]["client"], "1.0.0");
    }
}

#[test]
fn a_library_cannot_claim_a_binary_roots_local_module() {
    let tmp = Dir::new("registry-binary-module");
    let repos = directory(tmp.path(), "upstream");
    let binary = repository(&repos, "root", &[]);
    fs::rename(binary.join("src/root.mkt"), binary.join("src/local.mkt")).unwrap();
    fs::write(binary.join("src/main.mkt"), "mod local;\nfn main() {}\n").unwrap();
    let mut text =
        versioned_manifest("root", "1.0.0", &[]).replace("[library]\nmodules = [\"root\"]\n", "");
    text.push_str("client = { registry = \"example\", version = \"*\" }\n");
    let root = publish_manifest(&repos, "root", "1.0.0", &text);
    let old = publish(&repos, "client", "1.0.0", &[]);
    let text = versioned_manifest("client", "2.0.0", &[])
        .replace("modules = [\"client\"]", "modules = [\"local\"]");
    fs::rename(
        repos.join("client/src/client.mkt"),
        repos.join("client/src/local.mkt"),
    )
    .unwrap();
    let newest = publish_manifest(&repos, "client", "2.0.0", &text);
    let entries = [root, newest, old];
    for reverse in [false, true] {
        let index = repos.join("index.toml");
        let control = directory(tmp.path(), &format!("consumer-{reverse}"));
        let run = fetch_index(&control, &index, &entries[..2], reverse);
        assert_eq!(run.code, 1, "{}", run.summary());
        let message = run.messages_of("K0003").join("\n");
        assert!(
            message
                .contains("rejected client@2.0.0: module `local` is already owned by root@1.0.0"),
            "{message}"
        );
        let selected = ok(fetch_index(&control, &index, &entries, reverse), "fetch");
        assert_eq!(selected["registry"]["versions"]["client"], "1.0.0");
    }
}

#[test]
fn unauthenticated_candidate_aborts_instead_of_using_a_valid_older_release() {
    let tmp = Dir::new("registry-authentication");
    let repos = directory(tmp.path(), "upstream");
    let newest = publish(&repos, "leaf", "2.0.0", &[]);
    let mut record: toml::Table = toml::from_str(&newest).unwrap();
    record.insert("sha256".into(), toml::Value::String("0".repeat(64)));
    let entries = [
        publish(&repos, "root", "1.0.0", &[("leaf", "*")]),
        toml::to_string(&record).unwrap(),
        publish(&repos, "leaf", "1.0.0", &[]),
    ];
    for reverse in [false, true] {
        let control = directory(tmp.path(), &format!("consumer-{reverse}"));
        let run = fetch_index(&control, &repos.join("index.toml"), &entries, reverse);
        assert_eq!(run.code, 1, "{}", run.summary());
        let message = run.messages_of("K0003").join("\n");
        assert!(
            message.contains("leaf@2.0.0") && message.contains("tracked-file SHA-256 mismatch"),
            "{message}"
        );
        assert!(!control.join("Kamotsu.sources.lock").exists());
    }
}

#[test]
fn a_later_path_to_an_already_selected_transitive_range_needs_a_binding() {
    let tmp = Dir::new("registry-late-path");
    let repos = directory(tmp.path(), "upstream");
    let entries = [
        publish(&repos, "root", "1.0.0", &[("a", "*"), ("b", "*")]),
        publish(&repos, "a", "1.0.0", &[("leaf", "^1")]),
        publish(&repos, "b", "1.0.0", &[("zed", "*")]),
        publish(&repos, "leaf", "1.0.0", &[]),
        publish_paths(&repos, "zed", &["leaf"]),
    ];
    let index = repos.join("index.toml");
    for reverse in [false, true] {
        let control = directory(tmp.path(), &format!("consumer-{reverse}"));
        let message = refusal(fetch_index(&control, &index, &entries, reverse));
        assert!(
            message.contains("unranged path dependency leaf")
                && message.contains("root@1.0.0 -> b@1.0.0 -> zed@1.0.0"),
            "{message}"
        );
        assert!(!control.join("Kamotsu.sources.lock").exists());
    }
}

#[test]
fn missing_candidate_is_indeterminate_even_with_an_available_older_commit() {
    let tmp = Dir::new("registry-indeterminate");
    let repos = directory(tmp.path(), "upstream");
    let root = publish(&repos, "root", "1.0.0", &[("leaf", "*")]);
    let old = publish(&repos, "leaf", "1.0.0", &[]);
    let foreign = foreign(&repos, "3.0.0", "3.0.0");
    let checkout = repos.join("leaf");
    let offline = tmp.path().join("offline");
    common::copy_dir(&checkout, &offline);
    let newest = publish(&repos, "leaf", "2.0.0", &[]);
    fs::rename(&checkout, tmp.path().join("with-newest")).unwrap();
    fs::rename(offline, checkout).unwrap();
    let entries = [root, newest, old, foreign];
    let index = repos.join("index.toml");
    for reverse in [false, true] {
        let control = directory(tmp.path(), &format!("consumer-{reverse}"));
        for len in [3, 4] {
            let message = refusal(fetch_index(&control, &index, &entries[..len], reverse));
            for needle in ["leaf@2.0.0", "must be acquired", "--online"] {
                assert!(message.contains(needle), "{message}");
            }
            if len == 4 {
                assert!(
                    message.contains("bypassed leaf@3.0.0:") && message.contains("toolchain 3.0.0"),
                    "{message}"
                );
            }
            assert!(!control.join("Kamotsu.sources.lock").exists());
        }
        let forced = ok(
            indexed(&control, &index, FETCH, &["--pin", "leaf=1.0.0"]),
            "fetch",
        );
        assert_eq!(forced["registry"]["versions"]["leaf"], "1.0.0");
    }
}

#[test]
fn a_binary_candidate_is_bypassed_for_a_library() {
    let tmp = Dir::new("registry-binary-dependency");
    let repos = directory(tmp.path(), "upstream");
    let old = publish(&repos, "leaf", "1.0.0", &[]);
    let binary =
        versioned_manifest("leaf", "2.0.0", &[]).replace("[library]\nmodules = [\"leaf\"]\n", "");
    let entries = [
        publish(&repos, "root", "1.0.0", &[("leaf", "*")]),
        publish_manifest(&repos, "leaf", "2.0.0", &binary),
        old,
    ];
    for reverse in [false, true] {
        let control = directory(tmp.path(), &format!("consumer-{reverse}"));
        let selected = ok(
            fetch_index(&control, &repos.join("index.toml"), &entries, reverse),
            "fetch",
        );
        assert_eq!(selected["registry"]["versions"]["leaf"], "1.0.0");
        assert_eq!(
            selected["bypassed"],
            json!([{"name":"leaf","version":"2.0.0","reason":"binary package; its dependent requires a source library"}])
        );
    }
}

#[test]
fn preview_labels_a_numeric_downgrade() {
    let tmp = Dir::new("registry-downgrade");
    let repos = directory(tmp.path(), "upstream");
    let entries = [
        publish(&repos, "root", "1.0.0", &[("leaf", "^1")]),
        publish(&repos, "leaf", "1.9.0", &[]),
        publish(&repos, "leaf", "1.10.0", &[]),
    ];
    let index = repos.join("index.toml");
    for reverse in [false, true] {
        let control = directory(tmp.path(), &format!("consumer-{reverse}"));
        ok(fetch_index(&control, &index, &entries, reverse), "fetch");
        let preview = ["update", "leaf", "--preview", "--pin", "leaf=1.9.0"];
        let review = ok(indexed(&control, &index, &preview, &[]), "update");
        assert_eq!(
            review["versions"],
            json!([{"package":"leaf","old":"1.10.0","new":"1.9.0","downgrade":true}])
        );
        let human = indexed(&control, &index, &preview, &["--message-format", "human"]);
        assert_eq!(human.code, 0, "{}", human.summary());
        let text = String::from_utf8(human.stdout).unwrap();
        assert!(
            text.lines().any(|l| l.contains("leaf")
                && l.contains("1.10.0")
                && l.contains("1.9.0")
                && l.contains("downgrade")),
            "{text}"
        );
    }
}

#[test]
fn a_cold_update_refused_for_an_unbound_edge_only_acquires_reached_candidates() {
    let tmp = Dir::new("registry-cold-unbound");
    let repos = directory(tmp.path(), "upstream");
    let entries = [
        publish(&repos, "root", "1.0.0", &[("a", "*")]),
        publish(&repos, "a", "1.0.0", &[("heavy", "*")]),
        publish(&repos, "heavy", "1.0.0", &[]),
        publish_manifest(
            &repos,
            "a",
            "2.0.0",
            &versioned_manifest("a", "2.0.0", &["leaf"]),
        ),
        publish(&repos, "leaf", "1.0.0", &[]),
    ];
    let index = repos.join("index.toml");
    for reverse in [false, true] {
        let control = directory(tmp.path(), &format!("consumer-{reverse}"));
        ok(
            fetch_index(&control, &index, &entries[..3], reverse),
            "fetch",
        );
        let lock = control.join("Kamotsu.sources.lock");
        let starting = fs::read(&lock).unwrap();
        let objects = control.join("objects");
        fs::rename(&objects, control.join("saved-objects")).unwrap();
        write_index(&index, &entries, reverse);
        let message = refusal(indexed(
            &control,
            &index,
            &["update", "a", "--preview"],
            &[],
        ));
        assert!(
            message.contains("unranged path dependency leaf"),
            "{message}"
        );
        assert!(message.contains("root@1.0.0 -> a@2.0.0"), "{message}");
        assert_eq!(fs::read(lock).unwrap(), starting);
        for (entry, should_exist) in entries.iter().zip([true, false, false, true, false]) {
            let record: toml::Value = entry.parse().unwrap();
            let object = objects.join(record["sha256"].as_str().unwrap());
            assert_eq!(
                object.exists(),
                should_exist,
                "unexpected acquisition state for {}@{}",
                record["name"],
                record["version"]
            );
        }
    }
}
