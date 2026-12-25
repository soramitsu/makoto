//! Check the boundary between fitting, publishing checked source and replay.
use super::*;
use std::path::PathBuf;

fn fixture(tmp: &WorkDir, name: &str) -> PathBuf {
    let example = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples")
        .join(format!("learn-{name}"));
    let root = tmp.path().join("input");
    fs::create_dir_all(root.join("src")).unwrap();
    fs::copy(example.join("Kamotsu.toml"), root.join("Kamotsu.toml")).unwrap();
    for source in fs::read_dir(example.join("src")).unwrap() {
        let source = source.unwrap();
        fs::copy(source.path(), root.join("src").join(source.file_name())).unwrap();
    }
    for file in ["inputs.json", "domain.json"] {
        if example.join(file).is_file() {
            fs::copy(example.join(file), root.join(file)).unwrap();
        }
    }
    root
}

fn check(root: &Path, args: &[&str], expected: i32) {
    let reporter = Reporter::silent();
    let ctx = Ctx::new(root.to_owned(), &reporter);
    let flags: Vec<_> = args.iter().map(|s| s.to_string()).collect();
    assert_eq!(command(&ctx, &flags).unwrap(), expected, "{args:?}");
}

fn publish(root: &Path, out: &Path, args: &[&str]) -> Value {
    let mut flags = args.to_vec();
    flags.extend(["--out", out.to_str().unwrap()]);
    check(root, &flags, SUCCESS);
    assert!(!root.join("learn.json").exists());
    let result: Value = serde_json::from_slice(&fs::read(out.join("learn.json")).unwrap()).unwrap();
    assert_eq!(result["proof"]["assumptions"], 0);
    result
}

fn reject_warm_start(root: &Path, out: &Path, args: &[&str]) {
    let args = [args, &["--out", out.to_str().unwrap()]].concat();
    check(root, &args, FAILURE);
    assert!(!out.exists());
}

#[test]
fn constant_warm_start_must_improve_the_complete_search() {
    let tmp = WorkDir::create(&std::env::temp_dir()).unwrap();
    let root = fixture(&tmp, "warm-start");
    let out = tmp.path().join("output");
    let path = tmp.path().join("rows.json");
    let args = [
        "--item",
        "x::y",
        "--warm-start",
        "--selection",
        "static",
        "--architecture",
        "constant",
        "--inputs",
        path.to_str().unwrap(),
    ];
    // Zero is already a valid solution for every input.
    fs::write(&path, "[[0,0],[2,2],[3,255],[1,9]]").unwrap();
    reject_warm_start(&root, &out, &args);

    // A constant guess can save work even when it needs further updates.
    let rows: Vec<_> = (0..20).map(|target| [254, target]).collect();
    fs::write(&path, serde_json::to_vec(&rows).unwrap()).unwrap();
    let report = publish(&root, &out, &args);
    let v = &report["validation"];
    assert!(v["candidate_steps"].as_u64().unwrap() < v["teacher_steps"].as_u64().unwrap());
    let selected = v["selection_rows"].as_array().unwrap();
    assert_eq!(selected.len(), 4);
    for row in selected {
        let target = row["input"][1].as_i64().unwrap();
        assert!(254 - row["result"].as_i64().unwrap() <= target);
    }
}

#[test]
fn wide_warm_start_keeps_adjacent_signed_targets_distinct_through_selection() {
    let tmp = WorkDir::create(&std::env::temp_dir()).unwrap();
    let root = fixture(&tmp, "warm-start-wide");
    let out = tmp.path().join("output");
    let path = tmp.path().join("rows.json");
    // The targets differ below floating-point precision. Vary the initial
    // gaps independently so fitting a constant offset cannot solve the task.
    let base = num_bigint::BigInt::from(-1) << 320usize;
    let rows: Vec<_> = (0..15u32)
        .map(|i| {
            [
                (&base + 256u32 + i * i).to_string(),
                (&base + i).to_string(),
            ]
        })
        .collect();
    fs::write(&path, serde_json::to_vec(&rows).unwrap()).unwrap();
    let args = [
        "--item",
        "wide::trim_signed",
        "--warm-start",
        "--selection",
        "static",
        "--inputs",
        path.to_str().unwrap(),
        "--probes",
        "10",
        "--max-error",
        "0",
    ];
    let constant = [&args[..], &["--architecture", "constant"]].concat();
    reject_warm_start(&root, &out, &constant);

    let report = publish(&root, &out, &args);
    assert_eq!(report["generated_target"]["contract"], "teacher");
    let v = &report["validation"];
    assert_eq!(v["probes"]["pool_size"], rows.len());
    assert_eq!(v["inputs"], 10);
    assert_eq!(v["seed"]["inputs"], 8);
    assert_eq!(v["seed"]["exact"], 8);
    let selected = v["selection_rows"].as_array().unwrap();
    assert_eq!(selected.len(), 2);
    for row in selected {
        assert!(rows.iter().any(|input| row["input"] == json!(input)));
        assert_eq!(row["teacher"], row["input"][1]);
        assert_eq!(row["result"], row["teacher"]);
    }
}

#[test]
fn generated_warm_start_respects_both_unsigned_bounds() {
    let tmp = WorkDir::create(&std::env::temp_dir()).unwrap();
    let root = fixture(&tmp, "warm-start-wide");
    let report = publish(
        &root,
        &tmp.path().join("output"),
        &[
            "--item",
            "wide::trim_unsigned",
            "--warm-start",
            "--selection",
            "static",
            "--samples",
            "32",
            "--max-error",
            "0",
        ],
    );
    let v = &report["validation"];
    assert_eq!(v["sampling"], "generated");
    assert_eq!(v["seed"]["exact"], 25);
    let selected = v["selection_rows"].as_array().unwrap();
    assert_eq!(selected.len(), 7);
    for row in selected {
        let input = |i: usize| {
            row["input"][i]
                .as_str()
                .unwrap()
                .parse::<num_bigint::BigUint>()
                .unwrap()
        };
        assert_eq!(row["result"], input(0).min(input(1)).to_string());
    }
}

fn sequence(
    length: &str,
    shape: &str,
    scope: &str,
    method: &str,
    rows: usize,
    alter: impl FnOnce(&mut Value),
) {
    let tmp = WorkDir::create(&std::env::temp_dir()).unwrap();
    let root = fixture(&tmp, &format!("{length}-{shape}"));
    let out = tmp.path().join("output");
    let inputs = root.join("inputs.json");
    let domain = root.join("domain.json");
    let (teacher, target, width, channels) = match shape {
        "switch" => ("handoff::play", "handoff::preview", "1", 3),
        "graph" => ("flow::incoming", "flow::amounts", "1", 1),
        "tree" => ("tree::labels", "tree::both", "2", 2),
        _ => unreachable!(),
    };
    let mut args = vec![
        "--item",
        teacher,
        "--as",
        target,
        "--selection",
        "static",
        "--output-length",
        length,
        "--hidden-width",
        width,
        "--max-error",
        "0",
        "--inputs",
        inputs.to_str().unwrap(),
        "--prove-equivalent",
        if scope == "domain.json" {
            domain.to_str().unwrap()
        } else {
            scope
        },
    ];
    if shape == "tree" {
        args.extend(["--architecture", "fold"]);
    } else {
        args.extend(["--architecture", "gnn", "--hops", "1"]);
    }
    let mut report = publish(&root, &out, &args);
    assert_eq!(report["selection"], "static");
    assert_eq!(report["validation"]["output_rows"], rows);
    assert_eq!(report["validation"]["exact_coordinates"], rows * channels);
    assert_eq!(report["equivalence"]["method"], method);
    fs::remove_dir_all(root).unwrap();
    check(&out, &["--check-equivalence"], SUCCESS);

    // Keep the source, candidate and fit statistics intact. Scope and
    // symbolic execution counts must follow from independent replay.
    alter(&mut report["equivalence"]);
    fs::write(out.join("learn.json"), serde_json::to_vec(&report).unwrap()).unwrap();
    check(&out, &["--check-equivalence"], FAILURE);
}

#[test]
fn handoff_replays_the_recorded_finite_domain_without_training_data() {
    sequence(
        "sequence",
        "switch",
        "domain.json",
        "exhaustive-interpreter-v1",
        780,
        |p| p["inputs"] = json!(0),
    );
}

#[test]
fn stream_replay_recounts_teacher_branches() {
    sequence("stream", "graph", "all", "core-control-v1", 1859, |p| {
        p["teacher_branches"] = json!(0)
    });
}

#[test]
fn stopping_rule_replay_recounts_peeled_iterations() {
    sequence("stop", "tree", "all", "core-loop-v1", 179, |p| {
        p["teacher_peels"] = json!(0)
    });
}

#[test]
fn function_replay_binds_the_published_candidate() {
    sequence("function", "tree", "all", "core-identity-v1", 5124, |p| {
        p["candidate_digest"] = json!("")
    });
}

#[test]
fn predicate_replay_rejects_expanding_the_allocation_scope() {
    sequence(
        "predicate",
        "graph",
        "all-success",
        "core-reserve-v1",
        862,
        |p| p["domain"] = json!("all"),
    );
}

#[test]
fn refinement_repair_replays_the_same_policy_as_a_direct_comparison() {
    let tmp = WorkDir::create(&std::env::temp_dir()).unwrap();
    let root = fixture(&tmp, "refinement");
    let policy = [
        "--prove-refinement",
        "strict",
        "--predicate",
        "lookup::at_least_as_good",
    ];
    let mut args = vec![
        "--compare",
        "--item",
        "lookup::original",
        "--as",
        "lookup::indexed",
    ];
    args.extend(policy);
    let direct = publish(&root, &tmp.path().join("comparison"), &args);
    let identity = direct["refinement"]["policy_digest"].as_str().unwrap();
    let file = root.join("src/lookup.mkt");
    let broken = fs::read_to_string(&file)
        .unwrap()
        .replace("Outcome::Found(key)", "Outcome::Timeout");
    fs::write(&file, &broken).unwrap();
    let out = tmp.path().join("repaired");
    args[0] = "--synthesize";
    let report = publish(&root, &out, &args);
    assert_eq!(fs::read_to_string(&file).unwrap(), broken);
    assert_eq!(report["refinement"], direct["refinement"]);
    let log = out.join("synthesis.json");
    let search: Value = serde_json::from_slice(&fs::read(&log).unwrap()).unwrap();
    let winner = search["selected_attempt"].as_u64().unwrap() as usize;
    assert_eq!(
        search["attempts"][winner]["output_sources"],
        report["output_sources"]
    );
    fs::remove_file(log).unwrap();
    let replay = |mode: &str, pin: &str, status| {
        check(
            &out,
            &[
                "--check-refinement",
                "--prove-refinement",
                mode,
                "--predicate",
                "lookup::at_least_as_good",
                "--expect-policy",
                pin,
            ],
            status,
        );
    };
    replay("strict", identity, SUCCESS);
    replay("behavioral", identity, FAILURE);
    replay("strict", &"0".repeat(64), FAILURE);
    check(&out, &["--check-equivalence"], FAILURE);
}

#[test]
fn minimization_checks_the_entire_pool_before_spending_one_probe() {
    let tmp = WorkDir::create(&std::env::temp_dir()).unwrap();
    let root = fixture(&tmp, "minimize");
    let search = |budget: &str, pool: &[&str], status| {
        let mut flags = vec![
            "--minimize",
            "--item",
            "calibration::level",
            "--at-most",
            "0",
            "--probes",
            budget,
        ];
        flags.extend_from_slice(pool);
        check(&root, &flags, status);
    };
    search("4", &[], SUCCESS);
    search("3", &[], FAILURE);
    let rows = tmp.path().join("rows.json");
    let optimum = "245003304183075693693629717350873112248";
    for (other, expected) in [("0", SUCCESS), ("-1", FAILURE), (optimum, FAILURE)] {
        fs::write(&rows, format!(r#"[["{optimum}"],["{other}"]]"#)).unwrap();
        search("1", &["--inputs", rows.to_str().unwrap()], expected);
    }
    for name in ["learn.json", "Kamotsu.lock", "target/learn"] {
        assert!(!root.join(name).exists());
    }
}
