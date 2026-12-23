use super::super::structured::Structured;
use super::*;
use serde_json::json;

#[test]
fn two_hops_resolve_distinct_sources_behind_the_same_neighbor() {
    let (source, spec) = example("learn-graph", "paths");
    let args = &[
        "--item",
        "paths::signal",
        "--as",
        "paths::preview",
        "--inputs",
        concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../examples/learn-graph/graphs.json"
        ),
        "--max-error",
        "0",
        "--selection",
        "static",
    ][..];
    rejected(
        "paths",
        &source,
        &spec,
        &[args, &["--architecture", "gnn", "--hops", "1"]].concat(),
    );
    let report = exercise("paths", &source, &spec, &[args, &["--hops", "2"]].concat());
    let model = &report["model"];
    assert_eq!(model["encoder"], "graph");
    assert_eq!(model["family"], "gnn");
    assert_eq!(model["hops"], 2);
    assert_eq!(model["training_rows"], 25);
    assert_eq!(report["validation"]["exact"], 25);
    assert!(model["trials"]
        .as_array()
        .unwrap()
        .iter()
        .any(|trial| trial["capacity"] == 1
            && trial["rejection"] == "error budget"
            && trial["rank"].is_null()));
}

#[test]
fn auto_keeps_the_affine_reduction_when_only_the_root_matters() {
    let source = "
        pub fn pick(nodes: &[u8], src: &[u32], dst: &[u32], root: u32) -> u8 {
            if (root as usize) >= nodes.len() { return 0; }
            nodes[root as usize]
        }
        pub fn preview(nodes: &[u8], src: &[u32], dst: &[u32], root: u32) -> u8 {
            pick(&nodes, &src, &dst, root)
        }";
    let spec = "
        pub fn pick(nodes: &[u8], src: &[u32], dst: &[u32], root: u32) -> u8
            ensures root >= nodes.len() ==> result == 0;
        pub fn preview(nodes: &[u8], src: &[u32], dst: &[u32], root: u32) -> u8
            ensures root >= nodes.len() ==> result == 0;
        example pick([3, 7], [0], [1], 1) admits 7;
        example pick([9], [], [], 1) forbids 9;
        example preview([3, 7], [0], [1], 1) admits 7;
        example preview([9], [], [], 1) forbids 9;";
    let report = exercise(
        "values",
        source,
        spec,
        &[
            "--item",
            "values::pick",
            "--as",
            "values::preview",
            "--samples",
            "24",
            "--hops",
            "1",
            "--max-error",
            "0",
            "--optimize",
            "size",
        ],
    );
    let trials = report["model"]["trials"].as_array().unwrap();
    assert!(trials
        .iter()
        .any(|trial| trial["family"] == "affine" && trial["score"]["exact"] == 24));
    assert_eq!(report["model"]["encoder"], "graph");
    assert_eq!(report["validation"]["exact"], 24);
}

#[test]
fn attributed_graphs_learn_both_projections_and_reject_misaligned_rows() {
    let package = crate::load(
        &std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/learn-features"),
    )
    .unwrap();
    let p = package.program();
    let train = |sampling: &[&str]| {
        let args = [
            "--item",
            "features::signal",
            "--as",
            "features::preview",
            "--architecture",
            "gnn",
            "--hops",
            "2",
            "--max-error",
            "0",
            "--optimize",
            "accuracy",
        ];
        let opts = Options::parse(
            &args
                .iter()
                .chain(sampling)
                .map(|s| s.to_string())
                .collect::<Vec<_>>(),
        )
        .unwrap();
        let Source::Teacher(name) = &opts.source else {
            unreachable!()
        };
        let teacher = function(p, name, &opts.task).unwrap();
        let target = function(p, &opts.target, &opts.task).unwrap();
        Structured::train(p, teacher, target, &opts.task)
    };
    let fit = train(&["--samples", "128"]).unwrap().unwrap();
    let model = fit.model(0);
    assert_eq!(model["encoder"], "feature-graph");
    assert_eq!(model["node_weights"], json!([1, 2]));
    assert_eq!(model["edge_weights"], json!([2, -1]));
    assert_eq!(model["training_rows"], 128);
    assert_eq!(fit.benchmark_inputs().len(), 64);
    assert_eq!(fit.optimization(0), Some("small-graph-gather"));
    assert_ne!(fit.body(0, true), fit.body(0, false));

    let temp = crate::native::WorkDir::create(&std::env::temp_dir()).unwrap();
    let path = temp.path().join("graphs.json");
    let good = json!({"nodes":[[7,3]],"edges":[[0,0]],"edge_features":[[1,2]],"root":0});
    for (field, bad, reason) in [
        ("nodes", json!([[7]]), "expected 2 node channels"),
        ("edges", json!([[0, 1]]), "invalid graph vertex"),
        ("edge_features", json!([]), "one row per edge"),
        (
            "edge_features",
            json!([[1, 256]]),
            "edge features must be bytes",
        ),
    ] {
        let mut row = good.clone();
        row[field] = bad;
        std::fs::write(&path, json!([good, row]).to_string()).unwrap();
        let error = train(&["--inputs", path.to_str().unwrap()]).err().unwrap();
        assert!(
            error.starts_with("graph row 1:") && error.contains(reason),
            "{error}"
        );
    }
}

#[test]
fn recursive_teacher_trains_on_subtrees_and_validates_only_the_roots() {
    let (source, spec) = example("learn-fold", "tree");
    let args = &[
        "--item",
        "tree::score",
        "--as",
        "tree::preview",
        "--max-error",
        "0",
        "--selection",
        "static",
    ][..];
    rejected(
        "tree",
        &source,
        &spec,
        &[args, &["--samples", "8"]].concat(),
    );
    let inputs = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/learn-fold/trees.json"
    );
    let report = exercise(
        "tree",
        &source,
        &spec,
        &[args, &["--inputs", inputs]].concat(),
    );
    let model = &report["model"];
    assert_eq!(model["family"], "fold");
    assert_eq!(model["encoder"], "postorder");
    assert_eq!(model["training_nodes"], 108);
    assert_eq!(model["subtree_max_error"], 0);
    assert_eq!(
        model["active_features"],
        json!(["value", "left.result", "right.result"])
    );
    assert_eq!(report["validation"]["sampling"], "provided");
    assert_eq!(report["validation"]["exact"], 32);
}
