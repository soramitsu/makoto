//! Train through the package CLI, then check the emitted preview on new
//! inputs against hand-calculated results independent of the fitter.
use super::shapes::{array, check, check_native};
use super::{kamotsu, learn, repo, report, same_file, success, Dir, Run};
use makoto_core::IntTy::{U32, U8};
use makoto_interp::Value;
use serde_json::{json, Value as Json};
use std::fs;
use std::path::Path;

fn train(
    pkg: &Path,
    module: &str,
    data: &Path,
    architecture: &str,
    hops: usize,
    out: &Path,
) -> Run {
    learn(
        pkg,
        &[
            "--item",
            &format!("{module}::signal"),
            "--as",
            &format!("{module}::preview"),
            "--architecture",
            architecture,
            "--hops",
            &hops.to_string(),
            "--inputs",
            data.to_str().unwrap(),
            "--max-error",
            "0",
            "--selection",
            "native",
        ],
        out,
    )
}

fn fit_at_depth(package: &str, module: &str, architecture: &str, hops: usize, out: &Path) -> Json {
    let pkg = repo().join("examples").join(package);
    let data = pkg.join("graphs.json");
    let short = train(&pkg, module, &data, "gnn", hops - 1, out);
    assert!(
        short
            .messages_of("K0603")
            .iter()
            .any(|s| s.contains("--max-error")),
        "{}",
        short.summary()
    );
    assert!(!out.exists());
    success(train(&pkg, module, &data, architecture, hops, out));
    let info = report(
        out,
        &format!("{module}::signal"),
        &format!("{module}::preview"),
    );
    check_native(&info);
    assert_eq!(info["model"]["architecture"], architecture);
    assert_eq!(info["model"]["family"], "gnn");
    assert_eq!(info["model"]["hops"], hops);
    assert_eq!(info["model"]["layers"].as_array().unwrap().len(), hops);
    assert_eq!(info["validation"]["max_error"], 0);
    assert_eq!(info["proof"]["assumptions"], 0);
    same_file(&pkg, out, &format!("src/{module}.spec.mkt"));
    success(kamotsu(out, &["test", "--native"]));
    info
}

// Rows contain [base, extra] and [sender, destination, gain, loss].
// The Makoto signature borrows one slice per column.
fn features(
    nodes: &[[i128; 2]],
    edges: &[[i128; 4]],
    root: i128,
    expected: i128,
) -> (Vec<Value>, Value) {
    let mut args = vec![];
    for i in 0..2 {
        args.push(array(&nodes.iter().map(|x| x[i]).collect::<Vec<_>>(), U8));
    }
    for i in 0..4 {
        args.push(array(
            &edges.iter().map(|x| x[i]).collect::<Vec<_>>(),
            if i < 2 { U32 } else { U8 },
        ));
    }
    args.push(Value::int(root, U32));
    (args, Value::int(expected, U8))
}

#[test]
fn generated_feature_graphs_fit_without_observation_files_or_timing() {
    let temp = Dir::new("generated-graph");
    let out = temp.path().join("learned");
    success(learn(
        &repo().join("examples/learn-features"),
        &[
            "--item",
            "features::signal",
            "--as",
            "features::preview",
            "--samples",
            "128",
            "--hops",
            "2",
            "--max-error",
            "0",
            "--selection",
            "static",
        ],
        &out,
    ));
    let info = report(&out, "features::signal", "features::preview");
    assert_eq!(info["validation"]["sampling"], "generated");
    assert_eq!(info["validation"]["exact"], 128);
    assert_eq!(info["model"]["edge_weights"], json!([2, -1]));
    assert_eq!(info["model"]["node_weights"], json!([1, 2]));
    assert!(info["attempts"][0].get("native").is_none());
}

#[test]
fn automatic_selection_uses_both_node_and_edge_channels() {
    let temp = Dir::new("learn-feature-graph");
    let out = temp.path().join("learned");
    let info = fit_at_depth("learn-features", "features", "auto", 2, &out);
    let model = &info["model"];
    assert_eq!(info["validation"]["exact"], 32);
    assert_eq!(model["encoder"], "feature-graph");
    assert_eq!(model["node_channels"], 2);
    assert_eq!(model["edge_channels"], 2);
    assert_eq!(model["node_weights"], json!([1, 2]));
    assert_eq!(model["edge_weights"], json!([2, -1]));

    let nodes = [[17, 3], [1, 1], [42, 9]];
    let chain = [[0, 1, 5, 4], [1, 2, 7, 2]];
    let mut missing = features(&nodes, &chain, 2, 0);
    missing.0[5] = array(&[4], U8);
    check(
        &out,
        "features",
        vec![
            // The initial 23 becomes 29, then 41. Changing only the loss
            // clips the first message to zero, then the second edge adds 12.
            features(&nodes, &chain, 2, 41),
            features(&nodes, &[[0, 1, 5, 40], [1, 2, 7, 2]], 2, 12),
            // The parallel edges contribute 23 and 18 before the final +12.
            features(&nodes, &[[0, 1, 4, 8], [1, 2, 7, 2], [0, 1, 1, 7]], 2, 53),
            // Clip the initial projection to 255 before applying edge loss.
            features(
                &[[220, 40], [1, 2], [3, 4]],
                &[[0, 1, 0, 60], [1, 2, 10, 12]],
                2,
                203,
            ),
            features(&[[6, 4]; 65], &[[0, 1, 1, 3], [1, 64, 4, 1]], 64, 20),
            features(&nodes, &[[0, 1, 5, 4], [1, 2, 7, 2], [3, 0, 0, 0]], 2, 0),
            features(&[[6, 4]; 4097], &chain, 2, 0),
            features(&nodes, &[[0, 0, 1, 0]; 4097], 0, 0),
            missing,
        ],
    );
}

#[test]
fn eight_hops_propagate_signed_attributes_on_every_edge() {
    let temp = Dir::new("learn-deep-features");
    let out = temp.path().join("learned");
    let info = fit_at_depth("learn-deep-features", "relays", "gnn", 8, &out);
    assert_eq!(info["validation"]["exact"], 48);
    assert_eq!(info["model"]["node_weights"], json!([1, 2]));
    assert_eq!(info["model"]["edge_weights"], json!([2, -1]));
    // The first message clips to zero. Each remaining edge adds three.
    // The cycle crosses the initial projection's upper bound before loss.
    let mut path: Vec<_> = (0..8).map(|i| [i, i + 1, 3, 3]).collect();
    path[0] = [0, 1, 2, 80];
    check(
        &out,
        "relays",
        vec![
            features(&[[20, 7]; 9], &path, 8, 21),
            features(&[[221, 30]], &[[0, 0, 1, 9]], 0, 199),
        ],
    );
}

#[test]
fn invalid_feature_rows_are_rejected_before_training_or_publication() {
    let temp = Dir::new("learn-invalid-channels");
    let pkg = repo().join("examples/learn-features");
    let data = temp.path().join("graphs.json");
    let out = temp.path().join("out");
    let valid = json!({"nodes":[[7,3]],"edges":[[0,0]],"edge_features":[[1,2]],"root":0});
    let reject = |rows: &[Json], reason: &str| {
        fs::write(&data, serde_json::to_vec(rows).unwrap()).unwrap();
        let run = train(&pkg, "features", &data, "auto", 2, &out);
        assert!(
            run.messages_of("K0603").iter().any(|s| s.contains(reason)),
            "{}",
            run.summary()
        );
        assert!(!out.exists());
    };
    for (field, invalid) in [
        ("nodes", json!([[1], [2, 3]])),
        ("nodes", json!([[1, 256]])),
        ("edge_features", json!([])),
        ("edge_features", json!([[3, 7, 4]])),
        ("edge_features", json!([[8, -1]])),
        ("edges", json!([[0, 1]])),
        ("root", json!(1)),
        ("nodes", json!(vec![[1, 2]; 4097])),
    ] {
        let mut row = valid.clone();
        row[field] = invalid;
        reject(&[valid.clone(), row], "graph row 1");
    }
    let mut dense = valid.clone();
    dense["edges"] = json!(vec![[0, 0]; 4097]);
    dense["edge_features"] = json!(vec![[1, 2]; 4097]);
    reject(&[valid, dense.clone()], "graph row 1");
    // Each row now meets the per-graph bounds. Counting all four
    // edge columns plus the node channels exceeds the dataset limit.
    dense["edges"].as_array_mut().unwrap().pop();
    dense["edge_features"].as_array_mut().unwrap().pop();
    reject(&vec![dense; 16], "total input limit");
}

#[test]
fn eight_hops_distinguish_walks_of_length_seven_and_eight() {
    let temp = Dir::new("learn-eight-hops");
    let out = temp.path().join("learned");
    let info = fit_at_depth("learn-deep-graph", "walks", "gnn", 8, &out);
    assert_eq!(info["validation"]["exact"], 24);
    let graph = |nodes: &[i128], src: &[i128], dst: &[i128], root, expected| {
        (
            vec![
                array(nodes, U8),
                array(src, U32),
                array(dst, U32),
                Value::int(root, U32),
            ],
            Value::int(expected, U8),
        )
    };
    let src = [8, 7, 6, 5, 4, 3, 2, 1];
    let dst = [7, 6, 5, 4, 3, 2, 1, 0];
    let mut first = [1; 65];
    first[7] = 32;
    first[8] = 104;
    let mut second = first;
    second[8] = 2;
    check(
        &out,
        "walks",
        vec![
            graph(&first, &src, &dst, 0, 136),
            graph(&second, &src, &dst, 0, 34),
            // At root 3 the seven- and eight-edge walks start at 1 and 0.
            graph(
                &[3, 11, 19, 42, 5],
                &[0, 1, 2, 3, 4],
                &[1, 2, 3, 4, 0],
                3,
                14,
            ),
            graph(&[140], &[0], &[0], 0, 255),
            graph(&first, &src, &dst, 64, 0),
        ],
    );
}

#[test]
fn adaptive_hidden_width_keeps_supply_and_demand_separate() {
    let temp = Dir::new("hidden-balance");
    let out = temp.path().join("learned");
    let info = fit_at_depth("learn-hidden", "balance", "gnn", 2, &out);
    let model = &info["model"];
    assert_eq!(info["validation"]["exact"], 48);
    assert_eq!(model["encoder"], "hidden-graph");
    assert_eq!(model["hidden_width"], 2);
    let identity = json!([[1, 0], [0, 1]]);
    assert_eq!(model["node_weights"], identity);
    assert_eq!(model["edge_weights"], identity);
    for layer in model["layers"].as_array().unwrap() {
        assert_eq!(layer["incoming"], identity);
        assert_eq!(layer["own"], json!([[0, 0], [0, 0]]));
    }
    assert_eq!(model["readout"]["weights"], json!([1, -1]));
    assert!(model["trials"]
        .as_array()
        .unwrap()
        .iter()
        .any(|trial| trial["hidden_width"] == 1 && trial["rejection"] == "error budget"));
    assert_eq!(check_native(&info), 2);
    let edges = [[0, 1, 20, 5], [1, 2, 9, 2]];
    check(
        &out,
        "balance",
        vec![
            // Equal initial differences. Only the second supply saturates.
            features(&[[42, 30], [0, 0], [0, 0]], &edges, 2, 34),
            features(&[[242, 230], [0, 0], [0, 0]], &edges, 2, 18),
            features(&[[12, 4]; 65], &[[0, 1, 0, 0], [1, 64, 17, 5]], 64, 20),
            features(&[[8, 4]], &[[0, 0, 1, 2]; 17], 0, 0),
            features(&[[8, 4]], &[[0, 1, 1, 2]], 0, 0),
        ],
    );
}

#[test]
fn explicit_hidden_width_works_with_a_single_node_column() {
    let temp = Dir::new("hidden-relay");
    let out = temp.path().join("fit");
    let pkg = repo().join("examples/learn-relay");
    success(learn(
        &pkg,
        &[
            "--item",
            "relay::signal",
            "--as",
            "relay::preview",
            "--architecture",
            "gnn",
            "--hops",
            "4",
            "--hidden-width",
            "3",
            "--selection",
            "static",
            "--max-error",
            "0",
            "--inputs",
            pkg.join("graphs.json").to_str().unwrap(),
        ],
        &out,
    ));
    let info = report(&out, "relay::signal", "relay::preview");
    assert_eq!(info["model"]["hidden_width"], 3);
    assert_eq!(info["model"]["edge_channels"], 0);
    assert_eq!(info["model"]["node_channels"], 1);
    assert_eq!(info["validation"]["exact"], 12);
    assert!(info["model"]["trials"]
        .as_array()
        .unwrap()
        .iter()
        .all(|trial| trial["hidden_width"] == 3));
    check(
        &out,
        "relay",
        vec![(
            vec![
                array(&[53, 1, 1, 1, 1], U8),
                array(&[0, 1, 2, 3], U32),
                array(&[1, 2, 3, 4], U32),
                Value::int(4, U32),
            ],
            Value::int(53, U8),
        )],
    );
}
