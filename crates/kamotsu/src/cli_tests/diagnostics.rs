use super::*;

#[test]
fn an_open_item_exports_only_its_own_failed_goal_with_the_report_identity() {
    let tmp = Scratch::new();
    let root = &tmp.0;
    word(root);
    fs::write(root.join("src/word.mkt"), "pub fn value() -> u8 { 3 }\n").unwrap();
    let failed = run(
        root,
        &[
            "prove",
            "--item",
            "word::value",
            "--report",
            "report.json",
            "--export",
            "open",
        ],
        1,
    );
    let report: Value =
        serde_json::from_slice(&fs::read(root.join("report.json")).unwrap()).unwrap();
    let rows = report["obligations"].as_array().unwrap();
    let id = &failed.get("obligation")["id"];
    let row = rows.iter().find(|r| r["id"] == *id).unwrap();
    let requests: Vec<_> = fs::read_dir(root.join("open")).unwrap().collect();
    assert_eq!(requests.len(), 1);
    let request: Value =
        serde_json::from_slice(&fs::read(requests[0].as_ref().unwrap().path()).unwrap()).unwrap();
    assert_eq!(request["protocol"], "makoto.ai_request.v0");
    assert_eq!(request["obligation"]["id"], *id);
    assert_eq!(request["obligation"]["goal_digest"], row["goal"]);
    assert_eq!(request["history"][0]["reason"], row["reason"]);
    word(root);
    run(root, &["prove", "--export", "closed"], 0);
    assert_eq!(fs::read_dir(root.join("closed")).unwrap().count(), 0);
}

#[test]
fn assumption_ledger_blocks_publication_even_if_the_assertion_follows() {
    let tmp = Scratch::new();
    run(&tmp.0, &["new", "app"], 0);
    let root = tmp.0.join("app");
    fs::write(
        root.join("src/main.mkt"),
        "fn main() { assume false; assert false; }\n",
    )
    .unwrap();
    let audit = run(&root, &["audit"], 1);
    assert_eq!(audit.get("audit")["ledger"].as_array().unwrap().len(), 1);
    for args in [&["check"][..], &["build", "--release", "--unreviewed"], &["test"], &["run"]] {
        let refused = run(&root, args, 1);
        assert!(
            refused.get("diagnostic")["code"] == "K0203",
            "{:?}",
            refused.0
        );
    }
    assert!(!root.join("target/release").exists());
}

#[test]
fn absent_lean_is_reported_during_resolution_and_does_not_change_the_native_lock() {
    let tmp = Scratch::new();
    let root = &tmp.0;
    word(root);
    run(root, &["prove"], 0);
    let lock = fs::read(root.join("Kamotsu.lock")).unwrap();
    let planned = run(
        root,
        &["plan", "--release", "--lean-proofs", "--resolve-tools"],
        0,
    );
    let plan = planned.get("plan");
    assert!(plan["proof_profile"]["kernels"]
        .as_array()
        .unwrap()
        .iter()
        .any(|k| k["status"] == "unavailable"));
    let approval = &plan["approvals"][0];
    assert!(approval["approval_digest"].is_null());
    assert_eq!(approval["status"], "unavailable");
    let plain = invoke(root, &["plan", "--release", "--lean-proofs"], 0);
    assert!(plain.contains("installed identity not measured"));
    let measured = invoke(
        root,
        &["plan", "--release", "--lean-proofs", "--resolve-tools"],
        0,
    );
    assert!(measured.contains("unavailable on this host"));
    let record = root.join("approved.json");
    fs::write(&record, b"prior approval").unwrap();
    let failed = run(
        root,
        &[
            "plan",
            "--release",
            "--lean-proofs",
            "--emit",
            "approved.json",
            "--for",
            "release",
        ],
        3,
    );
    assert!(failed
        .0
        .iter()
        .any(|r| r.to_string().contains("no plan record was written")));
    assert_eq!(fs::read(record).unwrap(), b"prior approval");
    for args in [
        &["prove", "--lean-proofs"][..],
        &["build", "--release", "--unreviewed", "--lean-proofs"],
    ] {
        let failure = run(root, args, 3);
        assert!(failure.0.iter().any(|r| r["kind"] == "diagnostic"));
    }
    assert_eq!(fs::read(root.join("Kamotsu.lock")).unwrap(), lock);
    assert_eq!(run(root, &["check"], 0).get("check")["package"], "word");
}

#[test]
fn every_streamed_dependency_route_agrees_with_the_summary_count() {
    let tmp = Scratch::new();
    let base = &tmp.0;
    library(&base.join("leaf"), "leaf", "", "");
    let mut deps = "leaf={path='../leaf'}".to_owned();
    for level in 0..8 {
        let names = [format!("l{level}"), format!("r{level}")];
        for name in &names {
            library(&base.join(name), name, &deps, "");
        }
        deps = names.map(|n| format!("{n}={{path='../{n}'}}")).join("\n");
    }
    let root = base.join("app");
    library(&root, "app", &deps, "");
    let sample = run(&root, &["why", "leaf"], 0);
    assert_eq!(sample.get("why")["truncated"], true);
    let paths = run(&root, &["why", "leaf", "--all-paths"], 0);
    let summary = paths.get("why");
    assert_eq!(summary["streamed"], true);
    assert_eq!(summary["path_count"], sample.get("why")["path_count"]);
    let mut seen = std::collections::BTreeSet::new();
    for row in paths.0.iter().filter(|r| r["kind"] == "why-path") {
        let route = row["path"].as_array().unwrap();
        assert_eq!(route.len(), 10);
        assert_eq!(route[0], "app");
        assert_eq!(route[9], "leaf");
        assert!(seen.insert(row["path"].to_string()));
    }
    assert_eq!(seen.len(), 256);
    assert_eq!(summary["path_count"], seen.len());
}

#[test]
fn ambiguous_module_ownership_and_cycles_report_both_dependency_routes() {
    let tmp = Scratch::new();
    let base = &tmp.0;
    let app = base.join("app");
    library(
        &app,
        "app",
        "left={path='../left'}\nright={path='../right'}",
        "",
    );
    let left = base.join("left");
    let right = base.join("right");
    library(&left, "left", "", "");
    library(&right, "right", "", "");
    let manifest = right.join("Kamotsu.toml");
    let original = fs::read_to_string(&manifest).unwrap();
    fs::write(
        &manifest,
        original.replace("modules=[\"right\"]", "modules=[\"left\"]"),
    )
    .unwrap();
    fs::rename(right.join("src/right.mkt"), right.join("src/left.mkt")).unwrap();
    let clash = run(&app, &["plan"], 1);
    let reason = clash.get("diagnostic").to_string();
    assert!(
        reason.contains("owned by both") && reason.contains("right") && reason.contains("left"),
        "{reason}"
    );
    fs::remove_file(right.join("src/left.mkt")).unwrap();
    fs::write(&manifest, original).unwrap();
    let missing = run(&app, &["plan"], 1);
    assert!(missing
        .get("diagnostic")
        .to_string()
        .contains("src/right.mkt"));
    library(&right, "right", "left={path='../left'}", "");
    library(&left, "left", "right={path='../right'}", "");
    let cycle = run(&app, &["plan"], 1);
    let reason = cycle.get("diagnostic").to_string();
    assert!(
        reason.contains("cycle") && reason.contains("left") && reason.contains("right"),
        "{reason}"
    );
    assert!(!app.join("target").exists());
}

#[test]
fn locked_refusals_preserve_the_last_generation_and_explain_which_steps_ran() {
    let tmp = Scratch::new();
    let root = &tmp.0;
    word(root);
    let lock = root.join("Kamotsu.lock");
    let locked = ["build", "--release", "--unreviewed", "--locked"];
    let missing = run(root, &locked, 1);
    assert!(missing
        .get("diagnostic")
        .to_string()
        .contains("no Kamotsu.lock"));
    assert!(!lock.exists());
    let built = run(root, &["build", "--release", "--unreviewed"], 0);
    let dir = Path::new(built.get("release")["generation"].as_str().unwrap());
    let cert = dir.join("word.ofuda");
    let published = fs::read(&cert).unwrap();
    let original = fs::read(&lock).unwrap();
    fs::write(&lock, b"invalid lock").unwrap();
    let bad = run(root, &locked, 1);
    assert!(bad
        .0
        .iter()
        .any(|m| m.to_string().contains("cannot be read (--locked)")));
    assert_eq!(fs::read(&lock).unwrap(), b"invalid lock");
    fs::write(&lock, &original).unwrap();
    fs::write(root.join("src/word.mkt"), "pub fn value() -> u8 { 13 }\n").unwrap();
    let stale = run(root, &locked, 1);
    assert!(stale
        .0
        .iter()
        .any(|m| m.to_string().contains("lock is out of date")));
    for (step, status) in [
        ("goals", "failed"),
        ("search", "not-run"),
        ("publish", "not-run"),
    ] {
        let why = run(root, &["why", "--rebuild", step], 0);
        let report = why.get("rebuild");
        assert_eq!(report["step_status"], status, "{report}");
        assert_eq!(report["exit_code"], 1);
        if status == "not-run" {
            assert!(report["reasons"].to_string().contains("did not reach"));
        }
    }
    assert_eq!(fs::read(&lock).unwrap(), original);
    assert_eq!(fs::read(&cert).unwrap(), published);
    word(root);
    assert_eq!(
        run(root, &locked, 0).get("release")["generation"],
        built.get("release")["generation"]
    );
}

#[test]
fn stricter_verifier_policy_and_damaged_evidence_refuse_the_same_library_independently() {
    let tmp = Scratch::new();
    let root = &tmp.0;
    word(root);
    let built = run(root, &["build", "--release", "--unreviewed"], 0);
    let dir = Path::new(built.get("release")["generation"].as_str().unwrap());
    fs::copy(dir.join("word.ofuda"), root.join("copy.ofuda")).unwrap();
    fs::copy(dir.join("word"), root.join("copy")).unwrap();
    let copied = root.join("copy.evidence");
    fs::create_dir(&copied).unwrap();
    for entry in fs::read_dir(dir.join("word.evidence")).unwrap() {
        let entry = entry.unwrap();
        fs::write(
            copied.join(entry.file_name()),
            fs::read(entry.path()).unwrap(),
        )
        .unwrap();
    }
    let verify = ["verify", "--unreviewed", "copy.ofuda", "copy"];
    assert_eq!(run(root, &verify, 0).get("verify")["outcome"], "accepted");
    fs::write(
        root.join("strict.toml"),
        "[specification]\npositive_examples = 3\n",
    )
    .unwrap();
    let policy = run(
        root,
        &["verify", "--unreviewed", "copy.ofuda", "copy", "--policy", "strict.toml"],
        1,
    );
    assert!(policy
        .0
        .iter()
        .any(|m| m.to_string().contains("positive example")));
    let witness = fs::read_dir(&copied)
        .unwrap()
        .next()
        .unwrap()
        .unwrap()
        .path();
    let bytes = fs::read(&witness).unwrap();
    fs::remove_file(&witness).unwrap();
    let missing = run(root, &verify, 1);
    assert_eq!(missing.get("diagnostic")["code"], "O0805");
    fs::write(&witness, b"unrelated bytes").unwrap();
    let damaged = run(root, &verify, 1);
    assert!(damaged.get("diagnostic")["notes"]
        .to_string()
        .contains("verification step 5"));
    fs::write(&witness, bytes).unwrap();
    assert_eq!(run(root, &verify, 0).get("verify")["outcome"], "accepted");
}

#[test]
fn stale_approval_explains_changes_against_history_or_the_supplied_record() {
    let tmp = Scratch::new();
    let root = &tmp.0;
    word(root);
    let why = ["why", "--rebuild", "publish"];
    assert!(invoke(root, &why, 1).contains("no build history"));
    let emit = |file| {
        run(
            root,
            &["plan", "--release", "--emit", file, "--for", "release"],
            0,
        )
    };
    let first = emit("original.json");
    let expected = approval(first.get("plan"), "release")["approval_digest"]
        .as_str()
        .unwrap();
    let build = ["build", "--release", "--unreviewed", "--expect-plan", expected];
    let built = run(root, &build, 0);
    assert_eq!(built.get("plan-approval")["matched"], true);
    let lock = fs::read(root.join("Kamotsu.lock")).unwrap();
    fs::write(root.join("src/word.mkt"), "pub fn value() -> u8 { 13 }\n").unwrap();
    let next = emit("changed.json");
    let actual = &approval(next.get("plan"), "release")["approval_digest"];
    assert_ne!(actual, expected);
    let from_history = run(root, &build, 1);
    let with_file = |file| {
        run(
            root,
            &[
                "build",
                "--release", "--unreviewed",
                "--expect-plan",
                expected,
                "--plan-file",
                file,
            ],
            1,
        )
    };
    let from_file = with_file("original.json");
    let history = from_history.get("plan-approval");
    let file = from_file.get("plan-approval");
    assert_eq!(history["compared_with"], "build-history");
    assert_eq!(file["compared_with"], "plan-file");
    assert_eq!(file["actual"], *actual);
    assert_eq!(history["changes"], file["changes"]);
    assert!(file["changes"].to_string().contains("src/word.mkt"));
    let wrong = with_file("changed.json");
    assert!(wrong
        .get("diagnostic")
        .to_string()
        .contains("recomputed approval digest"));
    fs::write(root.join("changed.json"), b"{}").unwrap();
    assert!(with_file("changed.json")
        .get("diagnostic")
        .to_string()
        .contains("cannot use plan record"));

    // An unreadable history loses the comparison but never grants approval.
    fs::write(
        root.join("target/kamotsu/build-history-v1.json"),
        b"invalid",
    )
    .unwrap();
    assert!(invoke(root, &why, 1).contains("cannot read build history"));
    let unknown = run(root, &build, 1);
    let compared = unknown.get("plan-approval");
    assert_eq!(compared["matched"], false);
    assert_eq!(compared["actual"], *actual);
    assert!(compared["compared_with"].is_null());
    assert_eq!(fs::read(root.join("Kamotsu.lock")).unwrap(), lock);
}

#[test]
fn failed_admission_and_divergent_publication_preserve_existing_generation_bytes() {
    let tmp = Scratch::new();
    let root = &tmp.0;
    word(root);
    let build = |code| run(root, &["build", "--release", "--unreviewed"], code);
    let built = build(0);
    let generation = Path::new(built.get("release")["generation"].as_str().unwrap());
    let cert = generation.join("word.ofuda");
    let bytes = fs::read(&cert).unwrap();
    let refused = |code, step| {
        let failed = build(1);
        assert!(failed.0.iter().any(|d| d["code"] == code), "{:?}", failed.0);
        let why = run(root, &["why", "--rebuild", step], 0);
        assert_eq!(
            why.get("rebuild")["step_status"],
            "failed",
            "{step} {:?}",
            why.0
        );
        failed
    };
    fs::write(root.join("src/word.mkt"), "pub fn value() -> u8 { 0 }\n").unwrap();
    refused("K0301", "replay");
    word(root);
    let policy = root.join("Kotowari.toml");
    fs::write(&policy, "[specification]\npositive_examples = 3\n").unwrap();
    // Source specification policy runs during admission, before artifact policy.
    refused("K0303", "replay");
    let later = run(root, &["why", "--rebuild", "policy"], 0);
    assert_eq!(later.get("rebuild")["step_status"], "not-run");
    fs::remove_file(policy).unwrap();
    assert_eq!(fs::read(&cert).unwrap(), bytes);
    fs::write(&cert, b"different").unwrap();
    let failed = refused("K0306", "publish");
    let diff = failed.get("release-divergent");
    assert_eq!(diff["difference"], "content");
    assert!(diff["path"].as_str().unwrap().ends_with("word.ofuda"));
    assert_eq!(fs::read(&cert).unwrap(), b"different");
    fs::write(&cert, bytes).unwrap();
    assert_eq!(
        build(0).get("release")["ofuda"],
        built.get("release")["ofuda"]
    );
}
