//! An exact fit need not agree with the teacher beyond the training rows.
use super::shapes::check_native;
use super::{copy_package, edit, kamotsu, learn, repo, report, success, Dir, Run};
use serde_json::{json, Value};
use std::fs;
use std::path::Path;

const GRAPH: &[&str] = &[
    "--item",
    "flow::incoming",
    "--as",
    "flow::amounts",
    "--architecture",
    "gnn",
    "--hops",
    "1",
    "--hidden-width",
    "1",
];
const TREE: &[&str] = &[
    "--item",
    "tree::labels",
    "--as",
    "tree::both",
    "--architecture",
    "fold",
    "--hidden-width",
    "2",
];
const REPLAY: &[&str] = &["learn", "--check-equivalence"];

fn fit(pkg: &Path, args: &[&str], selection: &str, scope: &str, out: &Path) -> Run {
    let mut options = args.to_vec();
    options.extend([
        "--output-length",
        "learned",
        "--inputs",
        "inputs.json",
        "--max-error",
        "0",
        "--selection",
        selection,
        "--prove-equivalent",
        scope,
    ]);
    learn(pkg, &options, out)
}

fn replay(out: &Path, evidence: &Value) {
    let run = kamotsu(out, REPLAY);
    assert_eq!(run.code, 0, "{}\n{}", run.summary(), run.stderr);
    assert_eq!(&run.record("equivalence").unwrap()["equivalence"], evidence);
}

fn refused(run: Run, reason: &str) {
    assert_ne!(run.code, 0);
    assert!(run.has_error("K0603"), "{}", run.summary());
    assert!(run.summary().contains(reason), "{}", run.summary());
    assert!(run.record("equivalence").is_none());
    assert!(run.record("learn").is_none());
}

#[test]
fn learned_lengths_pass_native_selection_and_replay_every_input_in_the_domain() {
    let tmp = Dir::new("independent-length");
    for (kind, args, copies, train_bytes, inputs, output_rows) in [
        ("graph", GRAPH, 1, 32, 728, 1044),
        ("tree", TREE, 2, 96, 356, 1028),
    ] {
        let pkg = repo().join(format!("examples/learn-length-{kind}"));
        let out = tmp.path().join(kind);
        success(fit(&pkg, args, "native", "domain.json", &out));
        let mut info = report(&out, args[1], args[3]);
        check_native(&info);
        assert_eq!(info["proof"]["assumptions"], 0);
        assert_eq!(info["model"]["output_length"], "learned");
        assert_eq!(
            info["model"]["emission"],
            json!({"feature":0, "threshold":5, "below":0, "above":copies})
        );
        assert_eq!(info["validation"]["exact"], 16);
        assert_eq!(info["validation"]["coordinates"], train_bytes);
        assert_eq!(info["validation"]["exact_coordinates"], train_bytes);
        let evidence = &info["equivalence"];
        assert_eq!(evidence["method"], "exhaustive-interpreter-v1");
        assert_eq!(evidence["status"], "proved");
        assert_eq!(evidence["domain"]["kind"], kind);
        assert_eq!(evidence["inputs"], inputs);
        assert_eq!(evidence["output_rows"], output_rows);
        replay(&out, evidence);

        if kind == "graph" {
            // The manifest and sources still match. Replay must regenerate
            // the count, even if the stored claim has a successful status.
            let path = out.join("learn.json");
            let original = fs::read(&path).unwrap();
            info["equivalence"]["inputs"] = json!(inputs - 1);
            fs::write(&path, serde_json::to_vec(&info).unwrap()).unwrap();
            refused(kamotsu(&out, REPLAY), "proof differs from recomputation");
            fs::write(path, original).unwrap();

            let path = out.join("src/flow.mkt");
            let body = fs::read_to_string(&path).unwrap();
            let edited = body.replacen("x[j] >= 5", "x[j] >= 6", 1);
            assert_ne!(body, edited);
            fs::write(path, edited).unwrap();
            refused(kamotsu(&out, REPLAY), "equivalence source mismatch");
        }
    }
}

#[test]
fn identical_executable_models_replay_for_all_graph_and_tree_inputs() {
    let tmp = Dir::new("all-lengths");
    for (kind, args) in [("graph", GRAPH), ("tree", TREE)] {
        let pkg = repo().join(format!("examples/learn-length-{kind}"));
        let out = tmp.path().join(kind);
        success(fit(&pkg, args, "static", "all", &out));
        let info = report(&out, args[1], args[3]);
        let evidence = &info["equivalence"];
        assert_eq!(evidence["method"], "core-identity-v1");
        assert_eq!(evidence["domain"], "all");
        assert_eq!(evidence["status"], "proved");
        assert!(evidence["canonical_bytes"].as_u64().unwrap() > 0);
        assert_eq!(evidence["teacher_digest"], evidence["candidate_digest"]);
        replay(&out, evidence);
    }
}

#[test]
fn exact_training_cannot_hide_an_unseen_exception_or_publish_an_unproved_model() {
    let tmp = Dir::new("unseen-emission");
    let example = repo().join("examples/learn-length-graph");
    let pkg = tmp.path().join("counterexample");
    fs::create_dir(&pkg).unwrap();
    copy_package(&example, &pkg);
    fs::copy(example.join("inputs.json"), pkg.join("inputs.json")).unwrap();
    // 77 is absent from both the training set and the contract examples.
    // A learned threshold cannot reproduce this hole in the emission rule.
    edit(
        &pkg.join("src/flow.mkt"),
        "x[j] >= 5",
        "x[j] >= 5 && x[j] != 77",
    );
    let domain = json!({"kind":"graph", "max_nodes":1, "max_edges":0, "values":[4,5,77]});
    fs::write(pkg.join("larger.json"), domain.to_string()).unwrap();
    let out = tmp.path().join("rejected");
    let run = fit(&pkg, GRAPH, "static", "larger.json", &out);
    assert!(run.summary().contains("77"), "{}", run.summary());
    refused(run, "equivalence counterexample");
    assert!(!out.exists());
    refused(
        fit(&pkg, GRAPH, "static", "all", &out),
        "executable Core differs",
    );
    assert!(!out.exists());
}
