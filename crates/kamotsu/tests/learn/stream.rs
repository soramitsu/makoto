//! Prove the generated streams independently of the fitted parameters.
use super::shapes::check_native;
use super::{copy_package, edit, kamotsu, learn, repo, report, same_file, success, Dir, Run};
use serde_json::{json, Value};
use std::{fs, path::Path};

struct Example {
    kind: &'static str,
    item: &'static str,
    target: &'static str,
    channels: usize,
    inputs: usize,
    rows: usize,
}

const GRAPH: Example = Example {
    kind: "graph",
    item: "flow::incoming",
    target: "flow::amounts",
    channels: 1,
    inputs: 270,
    rows: 23_220,
};

const TREE: Example = Example {
    kind: "tree",
    item: "tree::labels",
    target: "tree::both",
    channels: 2,
    inputs: 108,
    rows: 9_288,
};

const REPLAY: &[&str] = &["learn", "--check-equivalence"];

fn fit(pkg: &Path, example: &Example, scope: &str, out: &Path) -> Run {
    let mut args = vec![
        "--item",
        example.item,
        "--as",
        example.target,
        "--max-error",
        "0",
        "--selection",
        "native",
        "--output-length",
        "stream",
        "--inputs",
        "inputs.json",
        "--prove-equivalent",
        scope,
    ];
    if example.kind == "graph" {
        args.extend([
            "--architecture",
            "gnn",
            "--hops",
            "1",
            "--hidden-width",
            "1",
        ]);
    } else {
        args.extend(["--architecture", "fold", "--hidden-width", "2"]);
    }
    learn(pkg, &args, out)
}

fn checked_example(example: &Example, scope: &str, out: &Path) -> Value {
    let pkg = repo().join(format!("examples/learn-stream-{}", example.kind));
    success(fit(&pkg, example, scope, out));
    same_file(&pkg, out, "Kamotsu.toml");
    let module = example.item.split_once("::").unwrap().0;
    same_file(&pkg, out, &format!("src/{module}.spec.mkt"));
    let info = report(out, example.item, example.target);
    assert_eq!(info["proof"]["assumptions"], 0);
    let model = &info["model"];
    assert_eq!(model["output_length"], "stream");
    assert_eq!(model["output_scope"], "sequence");
    assert_eq!(model["output_channels"], example.channels);
    assert_eq!(model["count"], json!({"source":"steps","scale":1,"bias":0}));
    let decoder = &model["decoder"];
    assert_eq!(decoder["kind"], "autoregressive");
    assert_eq!(decoder["index"], "low-byte");
    assert_eq!(decoder.get("limit"), Some(&Value::Null));
    assert!(decoder.get("length").is_none());
    let transition = if example.kind == "graph" {
        json!([{"weights":[1,-1,0],"bias":0}])
    } else {
        // Both channels must read the original row before either is assigned.
        json!([{"weights":[0,0,0,1,0],"bias":0}, {"weights":[0,0,1,0,0],"bias":0}])
    };
    assert_eq!(decoder["transition"], transition);
    let validation = &info["validation"];
    assert_eq!(validation["exact_lengths"], 16);
    assert_eq!(validation["exact"], 16);
    assert_eq!(validation["empty_outputs"], 1);
    assert_eq!(validation["output_rows"], 1859);
    assert_eq!(validation["exact_coordinates"], 1859 * example.channels);
    let run = kamotsu(out, REPLAY);
    assert_eq!(
        run.record("equivalence").unwrap()["equivalence"],
        info["equivalence"]
    );
    success(run);
    info
}

fn refused(run: Run, reason: &str) {
    assert_ne!(run.code, 0);
    assert!(run.summary().contains(reason), "{}", run.summary());
}

#[test]
fn native_stream_selection_covers_every_graph_or_tree_at_each_requested_length() {
    let tmp = Dir::new("stream-finite");
    for example in [&GRAPH, &TREE] {
        let out = tmp.path().join(example.kind);
        let mut info = checked_example(example, "domain.json", &out);
        assert_eq!(check_native(&info), 2);
        let proof = &info["equivalence"];
        assert_eq!(proof["method"], "exhaustive-interpreter-v1");
        assert_eq!(proof["domain"]["steps"], json!([0, 1, 257]));
        assert_eq!(proof["inputs"], example.inputs);
        assert_eq!(proof["output_rows"], example.rows);
        assert_eq!(proof["coordinates"], example.rows * example.channels);
        // The same number of cases at a shorter horizon cannot justify the
        // recorded row or byte counts. Replay must reconstruct all inputs.
        info["equivalence"]["domain"]["steps"][2] = json!(256);
        fs::write(out.join("learn.json"), serde_json::to_vec(&info).unwrap()).unwrap();
        refused(kamotsu(&out, REPLAY), "proof differs from recomputation");
    }
}

#[test]
fn control_equivalence_replays_swapped_and_nested_stream_branches() {
    let tmp = Dir::new("stream-control");
    for example in [&GRAPH, &TREE] {
        let out = tmp.path().join(example.kind);
        let mut info = checked_example(example, "all", &out);
        assert_eq!(check_native(&info), 1);
        let proof = &info["equivalence"];
        assert_eq!(proof["domain"], "all");
        assert_eq!(proof["method"], "core-control-v1");
        assert_ne!(proof["teacher_digest"], proof["candidate_digest"]);
        assert!(proof["symbolic_regions"].as_u64().unwrap() > 0);
        assert!(proof["decision_nodes"].as_u64().unwrap() > 0);
        let teacher = proof["teacher_branches"].as_u64().unwrap();
        let candidate = proof["candidate_branches"].as_u64().unwrap();
        assert!(candidate > 0);
        if example.kind == "tree" {
            assert!(
                teacher > candidate,
                "the teacher has an extra nested branch"
            );
        }
        info["equivalence"]["teacher_branches"] = json!(teacher + 1);
        fs::write(out.join("learn.json"), serde_json::to_vec(&info).unwrap()).unwrap();
        refused(kamotsu(&out, REPLAY), "proof differs from recomputation");
    }
}

#[test]
fn wrong_result_in_unseen_nested_arm_blocks_both_stream_proofs() {
    let tmp = Dir::new("stream-bad-branch");
    let src = repo().join("examples/learn-stream-tree");
    let pkg = tmp.path().join("changed");
    fs::create_dir(&pkg).unwrap();
    copy_package(&src, &pkg);
    fs::copy(src.join("inputs.json"), pkg.join("inputs.json")).unwrap();
    // Training covers sums above 255, but no node has a raw demand sum
    // of exactly 255. The error becomes visible on a single leaf.
    edit(
        &pkg.join("src/tree.mkt"),
        "if b == 255 { b as u8 }",
        "if b == 255 { 254u8 }",
    );
    fs::write(
        pkg.join("domain.json"),
        json!({"kind":"tree","max_nodes":1,"values":[255],"steps":[0,1]}).to_string(),
    )
    .unwrap();
    for (scope, reason) in [
        ("all", "executable Core differs"),
        ("domain.json", "equivalence counterexample"),
    ] {
        let out = tmp.path().join("never");
        refused(fit(&pkg, &TREE, scope, &out), reason);
        assert!(!out.exists());
    }
}
