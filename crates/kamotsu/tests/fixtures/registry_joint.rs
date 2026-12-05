//! Updates of several named packages and registry conflicts that name every request.
use super::*;

/// `update NAME... --index FILE --expect-index DIGEST EXTRA...`
fn update(control: &Path, index: &Path, names: &[&str], extra: &[&str]) -> Run {
    let expected = digest(control, index);
    let mut args = vec!["update"];
    args.extend_from_slice(names);
    args.extend([
        "--index",
        index.to_str().unwrap(),
        "--expect-index",
        &expected,
    ]);
    args.extend_from_slice(extra);
    kamotsu(control, &args)
}

fn refused(run: &Run) -> String {
    assert_eq!(run.code, 1, "{}", run.summary());
    assert!(run.record("update").is_none(), "{}", run.summary());
    let stdout = String::from_utf8_lossy(&run.stdout);
    assert!(!stdout.contains("proposal_digest"), "{stdout}");
    run.messages_of("K0003").join("\n")
}

fn target<'a>(review: &'a Value, name: &str) -> &'a Value {
    review["targets"]
        .as_array()
        .unwrap()
        .iter()
        .find(|t| t["package"] == name)
        .unwrap_or_else(|| panic!("no outcome for {name}: {review}"))
}

fn human(run: Run) -> String {
    assert_eq!(run.code, 0, "{}", run.summary());
    String::from_utf8(run.stdout).unwrap()
}

/// Publish a manifest whose registry dependencies are `(name, registry, range)`.
fn publish_from(repos: &Path, name: &str, version: &str, deps: &[(&str, &str, &str)]) -> String {
    let mut text = versioned_manifest(name, version, &[]);
    for (dep, registry, range) in deps {
        text.push_str(&format!(
            "{dep} = {{ registry = \"{registry}\", version = \"{range}\" }}\n"
        ));
    }
    publish_manifest(repos, name, version, &text)
}

#[test]
fn two_packages_that_cannot_move_alone_move_together_and_a_third_pin_is_held() {
    let tmp = Dir::new("registry-joint");
    let repos = directory(tmp.path(), "upstream");
    let first = vec![
        publish(
            &repos,
            "root",
            "1.0.0",
            &[("a", "*"), ("b", "*"), ("c", "*")],
        ),
        publish(&repos, "a", "1.0.0", &[("b", "^1")]),
        publish(&repos, "b", "1.0.0", &[]),
        publish(&repos, "c", "1.0.0", &[]),
    ];
    let mut entries = first.clone();
    entries.extend([
        publish(&repos, "a", "2.0.0", &[("b", "^2")]),
        publish(&repos, "b", "2.0.0", &[]),
        publish(&repos, "c", "1.1.0", &[]),
    ]);
    let index = repos.join("index.toml");
    let mut proposals = Vec::new();
    for reverse in [false, true] {
        let mut fetched = None;
        let mut controls = Vec::new();
        for name in ["applied", "stale"] {
            let control = directory(tmp.path(), &format!("{name}-{reverse}"));
            write_index(&index, &first, reverse);
            fetched = Some(ok(
                fetch(&control, &index, &digest(&control, &index)),
                "fetch",
            ));
            controls.push(control);
        }
        let fetched = fetched.unwrap();
        let (control, stale) = (&controls[0], &controls[1]);
        let lock = control.join("Kamotsu.sources.lock");
        let starting = fs::read(&lock).unwrap();
        write_index(&index, &entries, reverse);
        for (name, release, held, declaration) in [
            (
                "a",
                "a@2.0.0",
                "held b@1.0.0",
                "root@1.0.0 -> a@2.0.0: a/Kamotsu.toml [dependencies.b] requires version \"^2\"",
            ),
            (
                "b",
                "b@2.0.0",
                "held a@1.0.0",
                "root@1.0.0 -> a@1.0.0: a/Kamotsu.toml [dependencies.b] requires version \"^1\"",
            ),
        ] {
            for mode in [
                &["--preview"][..],
                &["--apply", &format!("sha256:{}", "0".repeat(64))],
            ] {
                let message = refused(&update(control, &index, &[name], mode));
                for expected in [
                    &format!("update target {name} can only stay at 1.0.0"),
                    &format!("{release} is not taken: {held} would have to move"),
                    declaration,
                    "in the update as well",
                ] {
                    assert!(message.contains(expected), "{expected}: {message}");
                }
                assert_eq!(fs::read(&lock).unwrap(), starting);
            }
            let text = update(
                control,
                &index,
                &[name],
                &["--preview", "--message-format", "human"],
            );
            assert_eq!(text.code, 1);
            assert!(!String::from_utf8_lossy(&text.stdout).contains("Proposal"));
        }

        let preview = ok(
            update(control, &index, &["a", "b"], &["--preview"]),
            "update",
        );
        let swapped = ok(
            update(control, &index, &["b", "a"], &["--preview"]),
            "update",
        );
        assert_eq!(preview, swapped);
        assert_eq!(preview["packages"], json!(["a", "b"]));
        assert_eq!(preview["unchanged"], false);
        for name in ["a", "b"] {
            let outcome = target(&preview, name);
            assert_eq!(outcome["outcome"], "moved", "{outcome}");
            assert_eq!(outcome["old"]["version"], "1.0.0");
            assert_eq!(outcome["new"]["version"], "2.0.0");
            assert_eq!(outcome["old"]["pin"], fetched["packages"][name]);
            assert_ne!(outcome["new"]["pin"], fetched["packages"][name]);
        }
        assert_eq!(
            preview["versions"],
            json!([{"package":"a","old":"1.0.0","new":"2.0.0"},{"package":"b","old":"1.0.0","new":"2.0.0"}])
        );
        assert!(!preview["pins"]
            .as_array()
            .unwrap()
            .iter()
            .any(|p| p["package"] == "c"));
        assert_eq!(preview["introduced"], json!([]));
        assert_eq!(preview["dropped"], json!([]));
        let text = human(update(
            control,
            &index,
            &["b", "a"],
            &["--preview", "--message-format", "human"],
        ));
        for expected in [
            "Preview update of a, b for root",
            "Target a  moved 1.0.0 → 2.0.0",
            "Target b  moved 1.0.0 → 2.0.0",
        ] {
            assert!(text.contains(expected), "{expected}: {text}");
        }
        assert_eq!(fs::read(&lock).unwrap(), starting);
        let id = preview["proposal_digest"].as_str().unwrap();
        let applied = ok(
            update(control, &index, &["a", "b"], &["--apply", id]),
            "update",
        );
        assert_eq!(applied["applied"], true);
        let replay = ok(kamotsu(control, &["fetch"]), "fetch");
        assert_eq!(
            replay["registry"]["versions"],
            json!({"root":"1.0.0","a":"2.0.0","b":"2.0.0","c":"1.0.0"})
        );
        for name in ["root", "c"] {
            assert_eq!(replay["packages"][name], fetched["packages"][name]);
        }

        // The same reviewed digest is stale once another update changes the starting lock.
        let stale_lock = stale.join("Kamotsu.sources.lock");
        let c = ok(update(stale, &index, &["c"], &["--preview"]), "update");
        ok(
            update(
                stale,
                &index,
                &["c"],
                &["--apply", c["proposal_digest"].as_str().unwrap()],
            ),
            "update",
        );
        let moved = fs::read(&stale_lock).unwrap();
        assert_ne!(moved, starting);
        let run = update(stale, &index, &["a", "b"], &["--apply", id]);
        assert_eq!(run.code, 1, "{}", run.summary());
        assert!(
            run.messages_of("K0003")
                .join("\n")
                .contains("differs from reviewed digest"),
            "{}",
            run.summary()
        );
        assert_eq!(fs::read(&stale_lock).unwrap(), moved);
        proposals.push(preview);
    }
    assert_eq!(proposals[0], proposals[1]);
}

#[test]
fn an_intermediate_release_and_a_partial_joint_update_report_each_target() {
    let tmp = Dir::new("registry-joint-partial");
    let repos = directory(tmp.path(), "upstream");
    let first = vec![
        publish(
            &repos,
            "root",
            "1.0.0",
            &[("a", "*"), ("b", "*"), ("e", "*")],
        ),
        publish(&repos, "a", "1.0.0", &[("b", "^1")]),
        publish(&repos, "b", "1.0.0", &[]),
        publish(&repos, "e", "1.0.0", &[]),
    ];
    let foreign =
        versioned_manifest("e", "2.0.0", &[]).replace("makoto = \"0.1.0\"", "makoto = \"9.0.0\"");
    let mut entries = first.clone();
    entries.extend([
        publish(&repos, "a", "1.5.0", &[("b", "^1")]),
        publish(&repos, "a", "2.0.0", &[("b", "^2")]),
        publish(&repos, "b", "2.0.0", &[]),
        publish_manifest(&repos, "e", "2.0.0", &foreign),
    ]);
    let index = repos.join("index.toml");
    let mut reviews = Vec::new();
    for reverse in [false, true] {
        let control = directory(tmp.path(), &format!("consumer-{reverse}"));
        write_index(&index, &first, reverse);
        ok(fetch(&control, &index, &digest(&control, &index)), "fetch");
        write_index(&index, &entries, reverse);
        let single = ok(update(&control, &index, &["a"], &["--preview"]), "update");
        let joint = ok(
            update(&control, &index, &["a", "e"], &["--preview"]),
            "update",
        );
        for review in [&single, &joint] {
            let a = target(review, "a");
            assert_eq!(a["outcome"], "moved");
            assert_eq!(a["new"]["version"], "1.5.0");
            let skipped = &a["not_taken"];
            assert_eq!(skipped.as_array().unwrap().len(), 1, "{a}");
            assert_eq!(skipped[0]["version"], "2.0.0");
            assert_eq!(skipped[0]["kind"], "excluded");
            assert_eq!(skipped[0]["held"][0]["package"], "b");
            assert_eq!(skipped[0]["held"][0]["version"], "1.0.0");
            assert!(
                skipped[0]["held"][0]["declarations"][0]
                    .as_str()
                    .unwrap()
                    .contains("a/Kamotsu.toml [dependencies.b] requires version \"^2\""),
                "{a}"
            );
            assert!(review["excluded"]
                .as_array()
                .unwrap()
                .iter()
                .any(|x| x["name"] == "a" && x["version"] == "2.0.0"));
        }
        let e = target(&joint, "e");
        assert_eq!(e["outcome"], "kept");
        assert_eq!(e["reason"], "no newer release is admissible");
        assert_eq!(e["not_taken"][0]["version"], "2.0.0");
        assert_eq!(e["not_taken"][0]["kind"], "bypassed");
        assert!(
            e["not_taken"][0]["reason"]
                .as_str()
                .unwrap()
                .contains("9.0.0"),
            "{e}"
        );
        assert_eq!(joint["bypassed"][0]["name"], "e");
        assert_eq!(
            joint["versions"],
            json!([{"package":"a","old":"1.0.0","new":"1.5.0"}])
        );
        let text = human(update(
            &control,
            &index,
            &["e", "a"],
            &["--preview", "--message-format", "human"],
        ));
        for expected in [
            "Preview update of a, e for root",
            "Target a  moved 1.0.0 → 1.5.0",
            "  a@2.0.0 not taken (excluded):",
            "    held b@1.0.0 would have to move",
            "Target e  kept 1.0.0: no newer release is admissible",
            "  e@2.0.0 not taken (bypassed):",
        ] {
            assert!(text.contains(expected), "{expected}: {text}");
        }
        reviews.push(joint);
    }
    assert_eq!(reviews[0], reviews[1]);
}

#[test]
fn update_refuses_a_repeated_name_an_unlocked_name_and_a_target_it_would_drop() {
    let tmp = Dir::new("registry-joint-targets");
    let repos = directory(tmp.path(), "upstream");
    let first = vec![
        publish(&repos, "root", "1.0.0", &[("a", "*")]),
        publish(&repos, "a", "1.0.0", &[("x", "*")]),
        publish(&repos, "x", "1.0.0", &[]),
    ];
    let mut entries = first.clone();
    entries.push(publish(&repos, "a", "2.0.0", &[]));
    let index = repos.join("index.toml");
    for reverse in [false, true] {
        let control = directory(tmp.path(), &format!("consumer-{reverse}"));
        write_index(&index, &first, reverse);
        ok(fetch(&control, &index, &digest(&control, &index)), "fetch");
        let lock = control.join("Kamotsu.sources.lock");
        let starting = fs::read(&lock).unwrap();
        write_index(&index, &entries, reverse);
        let repeated = update(&control, &index, &["a", "a"], &["--preview"]);
        assert_eq!(repeated.code, 2, "{}", repeated.summary());
        assert!(
            repeated.stderr.contains("`a` is named twice"),
            "{}",
            repeated.stderr
        );
        let unknown = refused(&update(
            &control,
            &index,
            &["a", "elsewhere"],
            &["--preview"],
        ));
        assert!(
            unknown.contains("package `elsewhere` is outside the source closure of `root`"),
            "{unknown}"
        );
        let dropped = refused(&update(&control, &index, &["a", "x"], &["--preview"]));
        assert!(
            dropped.contains("update target x is not reached"),
            "{dropped}"
        );
        assert_eq!(fs::read(&lock).unwrap(), starting);
        let alone = ok(update(&control, &index, &["a"], &["--preview"]), "update");
        assert_eq!(alone["dropped"], json!(["x"]));
        assert_eq!(alone["introduced"], json!([]));
        assert_eq!(target(&alone, "a")["new"]["version"], "2.0.0");
    }
}

#[test]
fn naming_a_path_target_with_another_package_still_needs_a_pin() {
    let tmp = Dir::new("registry-joint-path");
    let repos = directory(tmp.path(), "upstream");
    let first = vec![
        publish(&repos, "root", "1.0.0", &[("a", "*"), ("b", "*")]),
        publish_manifest(
            &repos,
            "a",
            "1.0.0",
            &versioned_manifest("a", "1.0.0", &["leaf"]),
        ),
        publish(&repos, "b", "1.0.0", &[("leaf", "^1")]),
        publish(&repos, "leaf", "1.0.0", &[]),
    ];
    let mut entries = first.clone();
    entries.extend([
        publish(&repos, "b", "2.0.0", &[("leaf", "^2")]),
        publish(&repos, "leaf", "2.0.0", &[]),
    ]);
    let index = repos.join("index.toml");
    for reverse in [false, true] {
        let control = directory(tmp.path(), &format!("consumer-{reverse}"));
        write_index(&index, &first, reverse);
        let expected = digest(&control, &index);
        let mut args = vec![
            "fetch",
            "--root",
            "root",
            "--version",
            "^1",
            "--pin",
            "leaf=1.0.0",
        ];
        args.extend([
            "--index",
            index.to_str().unwrap(),
            "--expect-index",
            &expected,
        ]);
        ok(kamotsu(&control, &args), "fetch");
        let lock = control.join("Kamotsu.sources.lock");
        let starting = fs::read(&lock).unwrap();
        write_index(&index, &entries, reverse);
        let message = refused(&update(&control, &index, &["leaf", "b"], &["--preview"]));
        for expected in [
            "unranged path dependency leaf",
            "a/Kamotsu.toml [dependencies.leaf] requires path \"../leaf\"",
            "--pin leaf=VERSION",
        ] {
            assert!(message.contains(expected), "{expected}: {message}");
        }
        assert_eq!(fs::read(&lock).unwrap(), starting);
        let pinned = ["--pin", "leaf=2.0.0"];
        let preview = ok(
            update(
                &control,
                &index,
                &["leaf", "b"],
                &[&["--preview"][..], &pinned].concat(),
            ),
            "update",
        );
        assert_eq!(
            preview["versions"],
            json!([{"package":"b","old":"1.0.0","new":"2.0.0"},{"package":"leaf","old":"1.0.0","new":"2.0.0"}])
        );
        let id = preview["proposal_digest"].as_str().unwrap();
        ok(
            update(
                &control,
                &index,
                &["b", "leaf"],
                &[&["--apply", id][..], &pinned].concat(),
            ),
            "update",
        );
        let replay = ok(kamotsu(&control, &["fetch"]), "fetch");
        assert_eq!(replay["registry"]["versions"]["a"], "1.0.0");
        assert_eq!(replay["registry"]["versions"]["leaf"], "2.0.0");
    }
}

#[test]
fn a_new_snapshot_alone_is_a_change_and_a_v1_digest_no_longer_applies() {
    let tmp = Dir::new("registry-joint-snapshot");
    let repos = directory(tmp.path(), "upstream");
    let first = vec![
        publish(&repos, "root", "1.0.0", &[("leaf", "^1")]),
        publish(&repos, "leaf", "1.0.0", &[]),
    ];
    let mut entries = first.clone();
    entries.push(publish(&repos, "orphan", "1.0.0", &[]));
    let index = repos.join("index.toml");
    let control = directory(tmp.path(), "consumer");
    write_index(&index, &first, false);
    let before = digest(&control, &index);
    ok(fetch(&control, &index, &before), "fetch");
    let lock = control.join("Kamotsu.sources.lock");
    let starting = fs::read(&lock).unwrap();
    let same = ok(
        update(&control, &index, &["leaf"], &["--preview"]),
        "update",
    );
    assert_eq!(same["unchanged"], true);
    assert_eq!(same["starting_lock"], same["proposed_lock"]);
    assert_eq!(
        target(&same, "leaf")["reason"],
        "the supplied index has no newer release"
    );
    let text = human(update(
        &control,
        &index,
        &["leaf"],
        &["--preview", "--message-format", "human"],
    ));
    assert!(text.contains("Nothing would change"), "{text}");

    for reverse in [false, true] {
        write_index(&index, &entries, reverse);
        let after = digest(&control, &index);
        assert_ne!(after, before);
        let review = ok(
            update(&control, &index, &["leaf"], &["--preview"]),
            "update",
        );
        assert_eq!(review["unchanged"], false);
        assert_ne!(review["starting_lock"], review["proposed_lock"]);
        assert_eq!(review["versions"], json!([]));
        assert_eq!(review["pins"], json!([]));
        assert_eq!(review["starting_index"], before);
        assert_eq!(review["proposed_index"], after);
        assert_eq!(target(&review, "leaf")["outcome"], "kept");
        let text = human(update(
            &control,
            &index,
            &["leaf"],
            &["--preview", "--message-format", "human"],
        ));
        assert!(!text.contains("Nothing would change"), "{text}");
        assert!(text.contains(&format!("Starting index {before}")), "{text}");
        assert!(text.contains(&format!("Proposed index {after}")), "{text}");

        // A digest reviewed under the first proposal schema names a different record.
        let mut record = review.as_object().unwrap().clone();
        let proposal = record.remove("proposal_digest").unwrap();
        for field in ["schema", "kind", "applied"] {
            record.remove(field);
        }
        let digest_of = |schema: &str| {
            let canonical = makoto_base::to_canonical(&json!([schema, record])).unwrap();
            makoto_base::digest(makoto_base::DigestKind::Source, canonical.as_bytes()).to_string()
        };
        assert_eq!(proposal, digest_of("makoto.source-update.v2"));
        let v1 = digest_of("makoto.source-update.v1");
        let run = update(&control, &index, &["leaf"], &["--apply", &v1]);
        assert_eq!(run.code, 1, "{}", run.summary());
        assert!(run
            .messages_of("K0003")
            .join("\n")
            .contains("differs from reviewed digest"));
        assert_eq!(fs::read(&lock).unwrap(), starting);
    }
    let review = ok(
        update(&control, &index, &["leaf"], &["--preview"]),
        "update",
    );
    ok(
        update(
            &control,
            &index,
            &["leaf"],
            &["--apply", review["proposal_digest"].as_str().unwrap()],
        ),
        "update",
    );
    assert_ne!(fs::read(&lock).unwrap(), starting);
    let replay = ok(kamotsu(&control, &["fetch"]), "fetch");
    assert_eq!(replay["registry"]["index_digest"], review["proposed_index"]);
}

#[test]
fn exact_pins_that_swap_module_owners_update_only_together() {
    let tmp = Dir::new("exact-joint");
    let repos = tmp.path().join("catalog");
    let control = tmp.path().join("control");
    fs::create_dir(&control).unwrap();
    repository(&repos, "root", &["a", "b", "c"]);
    for name in ["a", "b", "c"] {
        repository(&repos, name, &[]);
    }
    let own = |name: &str, module: &str| {
        let dir = repos.join(name);
        for entry in fs::read_dir(dir.join("src")).unwrap() {
            fs::remove_file(entry.unwrap().path()).unwrap();
        }
        fs::write(dir.join(format!("src/{module}.mkt")), "").unwrap();
        let text =
            manifest(name, &[]).replace(&format!("[\"{name}\"]"), &format!("[\"{module}\"]"));
        fs::write(dir.join("Kamotsu.toml"), text).unwrap();
        commit(&dir);
    };
    own("a", "m");
    own("b", "n");
    let names = ["root", "a", "b", "c"];
    let path = repos.join("sources.toml");
    let arg = path.to_str().unwrap();
    super::super::write_catalog(&path, &catalog(&repos, &names));
    let fetched = ok(
        kamotsu(&control, &["fetch", "--catalog", arg, "--root", "root"]),
        "fetch",
    );
    let lock = control.join("Kamotsu.sources.lock");
    let starting = fs::read(&lock).unwrap();
    own("a", "n");
    own("b", "m");
    fs::write(repos.join("c/README.md"), "a newer commit\n").unwrap();
    commit(&repos.join("c"));
    super::super::write_catalog(&path, &catalog(&repos, &names));
    let update = |args: &[&str]| {
        kamotsu(
            &control,
            &[&["update"][..], args, &["--catalog", arg]].concat(),
        )
    };
    for name in ["a", "b"] {
        let run = update(&[name, "--preview"]);
        assert_eq!(run.code, 1, "{}", run.summary());
        assert!(run.record("update").is_none());
        let message = run.messages_of("K0003").join("\n");
        assert!(message.contains("is owned by both"), "{message}");
        assert_eq!(fs::read(&lock).unwrap(), starting);
    }
    let preview = ok(update(&["b", "a", "--preview"]), "update");
    assert_eq!(preview["packages"], json!(["a", "b"]));
    for name in ["a", "b"] {
        let outcome = target(&preview, name);
        assert_eq!(outcome["outcome"], "moved", "{outcome}");
        assert_eq!(outcome["old"]["pin"], fetched["packages"][name]);
    }
    assert!(!preview["pins"]
        .as_array()
        .unwrap()
        .iter()
        .any(|p| p["package"] == "c"));
    ok(
        update(&[
            "a",
            "b",
            "--apply",
            preview["proposal_digest"].as_str().unwrap(),
        ]),
        "update",
    );
    let replay = ok(kamotsu(&control, &["fetch"]), "fetch");
    assert_eq!(replay["packages"]["c"], fetched["packages"]["c"]);
    assert_eq!(replay["packages"]["root"], fetched["packages"]["root"]);
    for name in ["a", "b"] {
        assert_eq!(
            replay["packages"][name],
            target(&preview, name)["new"]["pin"]
        );
    }
}

#[test]
fn an_exact_target_that_the_proposed_catalog_no_longer_reaches_is_refused() {
    let tmp = Dir::new("exact-joint-dropped");
    let repos = tmp.path().join("catalog");
    let control = tmp.path().join("control");
    fs::create_dir(&control).unwrap();
    repository(&repos, "root", &["a"]);
    let a = repository(&repos, "a", &["x"]);
    repository(&repos, "x", &[]);
    let names = ["root", "a", "x"];
    let path = repos.join("sources.toml");
    let arg = path.to_str().unwrap();
    super::super::write_catalog(&path, &catalog(&repos, &names));
    let fetched = ok(
        kamotsu(&control, &["fetch", "--catalog", arg, "--root", "root"]),
        "fetch",
    );
    let lock = control.join("Kamotsu.sources.lock");
    let starting = fs::read(&lock).unwrap();
    // The proposed pin of a stops declaring x; the catalog still offers x unchanged.
    fs::write(a.join("Kamotsu.toml"), manifest("a", &[])).unwrap();
    commit(&a);
    super::super::write_catalog(&path, &catalog(&repos, &names));
    let update = |args: &[&str]| {
        kamotsu(
            &control,
            &[&["update"][..], args, &["--catalog", arg]].concat(),
        )
    };
    let zero = format!("sha256:{}", "0".repeat(64));
    for args in [&["a", "x", "--preview"][..], &["x", "a", "--apply", &zero]] {
        let message = refused(&update(args));
        assert!(
            message.contains("update target `x` is not reached by the proposed source graph of `root`: no selected manifest declares it"),
            "{message}"
        );
        assert!(
            message.contains("update without naming `x`; the proposal then lists it as dropped"),
            "{message}"
        );
        assert_eq!(fs::read(&lock).unwrap(), starting);
    }
    let alone = ok(update(&["a", "--preview"]), "update");
    assert_eq!(alone["dropped"], json!(["x"]));
    assert_eq!(target(&alone, "a")["outcome"], "moved");
    assert_eq!(target(&alone, "a")["old"]["pin"], fetched["packages"]["a"]);
    assert_eq!(fs::read(&lock).unwrap(), starting);
}

#[test]
fn a_registry_conflict_names_both_requests_and_a_newer_candidate_making_it_is_bypassed() {
    let tmp = Dir::new("registry-joint-conflict");
    let repos = directory(tmp.path(), "upstream");
    let index = repos.join("index.toml");
    // Each published manifest is a new commit, so every record is published once.
    let root = publish(&repos, "root", "1.0.0", &[("p", "*"), ("q", "*")]);
    let leaf = publish(&repos, "leaf", "1.0.0", &[]);
    let mut matching = Vec::new();
    for (home, away) in [("p", "q"), ("q", "p")] {
        matching.push(publish_from(
            &repos,
            home,
            "1.0.0",
            &[("leaf", "example", "^1")],
        ));
        let entries = [
            root.clone(),
            matching.last().unwrap().clone(),
            publish_from(&repos, away, "1.0.0", &[("leaf", "away", "^1")]),
            leaf.clone(),
        ];
        let mut diagnostics = Vec::new();
        for reverse in [false, true] {
            let control = directory(tmp.path(), &format!("{home}-{reverse}"));
            write_index(&index, &entries, reverse);
            let run = fetch(&control, &index, &digest(&control, &index));
            assert_eq!(run.code, 1, "{}", run.summary());
            let message = run.messages_of("K0003").join("\n");
            for expected in [
                "conflicting registries for leaf: the supplied index is registry \"example\"".to_owned(),
                format!("root@1.0.0 -> {home}@1.0.0: {home}/Kamotsu.toml:10:1 [dependencies.leaf] requires version \"^1\" from registry \"example\""),
                format!("root@1.0.0 -> {away}@1.0.0: {away}/Kamotsu.toml:10:1 [dependencies.leaf] requires version \"^1\" from registry \"away\""),
                format!("rejected {away}@1.0.0:"),
            ] {
                assert!(message.contains(&expected), "{expected}: {message}");
            }
            assert!(!control.join("Kamotsu.sources.lock").exists());
            diagnostics.push(message);
        }
        assert_eq!(diagnostics[0], diagnostics[1]);
    }

    let first = vec![root, matching[0].clone(), matching[1].clone(), leaf];
    let mut entries = first.clone();
    entries.push(publish_from(
        &repos,
        "q",
        "2.0.0",
        &[("leaf", "away", "^1")],
    ));
    for reverse in [false, true] {
        let fresh = directory(tmp.path(), &format!("fresh-{reverse}"));
        write_index(&index, &entries, reverse);
        let selected = ok(fetch(&fresh, &index, &digest(&fresh, &index)), "fetch");
        assert_eq!(selected["registry"]["versions"]["q"], "1.0.0");
        let bypassed = selected["bypassed"].as_array().unwrap();
        assert_eq!(bypassed.len(), 1, "{selected}");
        assert_eq!(bypassed[0]["name"], "q");
        assert_eq!(bypassed[0]["version"], "2.0.0");
        let reason = bypassed[0]["reason"].as_str().unwrap();
        for expected in [
            "p/Kamotsu.toml:10:1 [dependencies.leaf] requires version \"^1\" from registry \"example\"",
            "root@1.0.0 -> q@2.0.0: q/Kamotsu.toml:10:1 [dependencies.leaf] requires version \"^1\" from registry \"away\"",
        ] {
            assert!(reason.contains(expected), "{expected}: {reason}");
        }

        let control = directory(tmp.path(), &format!("locked-{reverse}"));
        write_index(&index, &first, reverse);
        ok(fetch(&control, &index, &digest(&control, &index)), "fetch");
        write_index(&index, &entries, reverse);
        let review = ok(update(&control, &index, &["q"], &["--preview"]), "update");
        let q = target(&review, "q");
        assert_eq!(q["outcome"], "kept");
        assert_eq!(q["not_taken"][0]["version"], "2.0.0");
        assert_eq!(q["not_taken"][0]["kind"], "bypassed");
        assert_eq!(review["bypassed"], selected["bypassed"]);
    }
}
