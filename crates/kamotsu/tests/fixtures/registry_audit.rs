use super::*;

#[test]
fn plain_audit_keeps_the_capability_and_ledger_report() {
    let tmp = Dir::new("plain-audit");
    let root = tmp.path();
    fs::write(root.join("Kamotsu.toml"), "[package]\nname = \"demo\"\nversion = \"1.0.0\"\nedition = \"2027\"\n[toolchain]\nmakoto = \"0.1.0\"\n").unwrap();
    fs::create_dir(root.join("src")).unwrap();
    fs::write(root.join("src/main.mkt"), "fn main() {}\n").unwrap();
    let plain = ok(kamotsu(root, &["audit"]), "audit");
    assert_eq!(
        plain,
        json!({
            "schema": "makoto.kamotsu.message.v0", "kind": "audit",
            "granted": [], "used": [], "reachable": [], "ledger": [],
            "functions": [{"function":"main::main", "declared":[], "charged":[]}]
        })
    );
    let human = kamotsu(root, &["audit", "--message-format", "human"]);
    assert_eq!(human.code, 0, "{}", human.summary());
    assert_eq!(String::from_utf8(human.stdout).unwrap(),
        "capabilities\n  granted:   []\n  used:      []\n  reachable: []  (from main::main)\nfunctions\n  main::main: uses [], charged []\nassumption ledger: 0 entries\n");
    assert!(human
        .stderr
        .contains("capabilities confined to the grant; ledger has 0 entries"));
}

#[test]
fn audit_refuses_positionals_and_fetch_or_update_options() {
    let tmp = Dir::new("audit-usage");
    let mut failures = Vec::new();
    for args in [
        &["stray"][..],
        &["--root", "a"],
        &["--preview"],
        &["--apply", "digest"],
        &["--online"],
        &["--catalog", "catalog.toml"],
        &["--pin", "a=1.0.0"],
        &["--previous-index", "old.toml"],
    ] {
        for prefix in [&["audit"][..], &["audit", "--index", "unused.toml"]] {
            let run = kamotsu(tmp.path(), &[prefix, args].concat());
            if run.code != 2 || !run.stderr.contains("error[K0001]") {
                failures.push(format!("{prefix:?} {args:?} returned {}", run.summary()));
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn audit_reports_notices_and_unknown_pins_alongside_the_compiler_audit() {
    let tmp = Dir::new("registry-audit");
    let repos = directory(tmp.path(), "upstream");
    let control = directory(tmp.path(), "control");
    let index = repos.join("index.toml");
    let path = index.to_str().unwrap();
    let root = publish(&repos, "root", "1.0.0", &[("leaf", "^1")]);
    let leaf = publish(&repos, "leaf", "1.1.0", &[]);
    write_index(&index, &[root.clone(), leaf.clone()], false);
    let initial = digest(&control, &index);
    ok(fetch(&control, &index, &initial), "fetch");

    let plain = ok(kamotsu(&control, &["audit"]), "audit");
    let mut clean = ok(kamotsu(&control, &["audit", "--index", path]), "audit");
    assert_eq!(clean["registry"]["findings"], json!([]));
    clean.as_object_mut().unwrap().remove("registry");
    assert_eq!(clean, plain);

    // The indexed run still checks the control directory's local proof lock.
    let proof_lock = control.join("Kamotsu.lock");
    fs::create_dir(&proof_lock).unwrap();
    let plain_failure = kamotsu(&control, &["audit"]);
    let indexed_failure = kamotsu(&control, &["audit", "--index", path]);
    assert_eq!((plain_failure.code, indexed_failure.code), (1, 1));
    assert_eq!(
        plain_failure.messages_of("K0003"),
        indexed_failure.messages_of("K0003")
    );
    assert_eq!(
        indexed_failure.record("audit").unwrap()["registry"]["findings"],
        json!([])
    );
    fs::remove_dir(&proof_lock).unwrap();

    for (fields, yanked, advisory) in [
        ("yanked = true\n", true, None),
        (
            "advisory = \"incorrect length check\"\n",
            false,
            Some("incorrect length check"),
        ),
    ] {
        write_index(&index, &[root.clone(), format!("{leaf}{fields}")], true);
        let rejected = kamotsu(
            &control,
            &["audit", "--index", path, "--expect-index", &initial],
        );
        assert_eq!(rejected.code, 1);
        assert!(rejected
            .messages_of("K0003")
            .join(" ")
            .contains("index digest differs"));
        let next = digest(&control, &index);
        let audited = kamotsu(
            &control,
            &["audit", "--expect-index", &next, "--index", path],
        );
        assert_eq!(audited.code, 1, "{}", audited.summary());
        let report = audited.record("audit").unwrap();
        assert_eq!(report["ledger"], plain["ledger"]);
        assert_eq!(report["functions"], plain["functions"]);
        assert_eq!(report["registry"]["index_digest"], next);
        let findings = report["registry"]["findings"].as_array().unwrap();
        assert_eq!(findings.len(), 1);
        assert_eq!(findings[0]["package"], "leaf");
        assert_eq!(findings[0]["version"], "1.1.0");
        assert_eq!(findings[0]["yanked"], yanked);
        assert_eq!(findings[0]["advisory"], json!(advisory));
        let human = kamotsu(
            &control,
            &["audit", "--index", path, "--message-format", "human"],
        );
        let text = String::from_utf8(human.stdout).unwrap();
        assert_eq!(human.code, 1);
        for expected in [
            "leaf",
            "1.1.0",
            advisory.unwrap_or("yanked"),
            "assumption ledger",
        ] {
            assert!(text.contains(expected), "{text}");
        }
    }

    write_index(&index, &[format!("{root}yanked = true\n")], false);
    // Findings are available from a registry lock even if the compiler can't load its sources.
    fs::rename(control.join("objects"), tmp.path().join("offline")).unwrap();
    let unknown = kamotsu(&control, &["audit", "--index", path]);
    assert_eq!(unknown.code, 1, "{}", unknown.summary());
    let findings = unknown.record("audit").unwrap()["registry"]["findings"]
        .as_array()
        .unwrap();
    assert_eq!(findings.len(), 2);
    assert_eq!(findings[0]["package"], "leaf");
    assert_eq!(findings[0]["version"], "1.1.0");
    assert_eq!(findings[0]["unknown"], true);
    assert_eq!(findings[1]["package"], "root");
    assert_eq!(findings[1]["yanked"], true);
    assert!(unknown.has_error("K0003"));
}

#[test]
fn preview_shows_old_and_proposed_notices_from_the_reviewed_snapshot() {
    let tmp = Dir::new("registry-preview-notices");
    let repos = directory(tmp.path(), "upstream");
    let control = directory(tmp.path(), "control");
    let index = repos.join("index.toml");
    let path = index.to_str().unwrap();
    let mut entries = vec![
        publish(&repos, "root", "1.0.0", &[("leaf", "^1")]),
        publish(&repos, "leaf", "1.0.0", &[]),
    ];
    write_index(&index, &entries, false);
    ok(fetch(&control, &index, &digest(&control, &index)), "fetch");
    entries[1].push_str("yanked = true\nadvisory = \"upgrade to 1.1\"\n");
    entries.push(format!(
        "{}advisory = \"review feature X\"\n",
        publish(&repos, "leaf", "1.1.0", &[])
    ));
    write_index(&index, &entries, true);
    let next = digest(&control, &index);
    let preview = [
        "update",
        "leaf",
        "--preview",
        "--index",
        path,
        "--expect-index",
        &next,
    ];
    let report = ok(kamotsu(&control, &preview), "update");
    let findings = &report["registry_findings"];
    for (side, version, yanked, advisory) in [
        ("old", "1.0.0", true, "upgrade to 1.1"),
        ("proposed", "1.1.0", false, "review feature X"),
    ] {
        let notices = findings[side].as_array().unwrap();
        assert_eq!(notices.len(), 1);
        assert_eq!(notices[0]["package"], "leaf");
        assert_eq!(notices[0]["version"], version);
        assert_eq!(notices[0]["yanked"], yanked);
        assert_eq!(notices[0]["advisory"], advisory);
    }
    let human = kamotsu(
        &control,
        &[&preview[..], &["--message-format", "human"]].concat(),
    );
    let text = String::from_utf8(human.stdout).unwrap();
    assert_eq!(human.code, 0);
    for expected in [
        "old selection",
        "yanked",
        "upgrade to 1.1",
        "proposed selection",
        "review feature X",
    ] {
        assert!(text.contains(expected), "{text}");
    }
}

#[test]
fn audit_of_catalog_pins_reads_versions_from_verified_manifests() {
    let tmp = Dir::new("registry-audit-exact");
    let repos = directory(tmp.path(), "upstream");
    let control = directory(tmp.path(), "control");
    let entry = publish(&repos, "leaf", "1.1.0", &[]);
    let catalog_path = repos.join("sources.toml");
    super::super::write_catalog(&catalog_path, &catalog(&repos, &["leaf"]));
    ok(
        kamotsu(
            &control,
            &[
                "fetch",
                "--root",
                "leaf",
                "--catalog",
                catalog_path.to_str().unwrap(),
            ],
        ),
        "fetch",
    );
    let index = repos.join("index.toml");
    write_index(
        &index,
        &[format!("{entry}advisory = \"update recommended\"\n")],
        false,
    );
    let run = kamotsu(&control, &["audit", "--index", index.to_str().unwrap()]);
    assert_eq!(run.code, 1, "{}", run.summary());
    let finding = &run.record("audit").unwrap()["registry"]["findings"][0];
    assert_eq!(finding["version"], "1.1.0");
    assert_eq!(finding["advisory"], "update recommended");
}
