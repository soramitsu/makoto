//! Verify the result using independently chosen arguments, including inputs
//! outside the learner's generated distributions and guarded fast paths.
use super::{fixture, kamotsu, learn, repo, report, same_file, success, Dir, TONE};
use makoto_core::{FnId, IntTy, QName};
use makoto_interp::{Interpreter, Outcome, Value};
use serde_json::{json, Value as Json};
use std::fs;
use std::path::Path;

pub(super) fn check_native(info: &Json) -> usize {
    assert_eq!(info["selection"], "native");
    let attempts = info["attempts"].as_array().unwrap();
    let index = info["selected_attempt"].as_u64().unwrap() as usize;
    let best = attempts[index]["native"]["candidate_ns"].as_f64().unwrap();
    let mut verified = 0;
    for attempt in attempts {
        if attempt["accepted"] == false {
            assert!(attempt.get("native").is_none());
            continue;
        }
        let native = &attempt["native"];
        assert!(native["teacher_ns"].as_f64().unwrap() > 0.);
        assert!(native["candidate_ns"].as_f64().unwrap() >= best);
        assert_eq!(native["paired_batch_ns"].as_array().unwrap().len(), 16);
        assert_eq!(native["measurement"], "batch-throughput");
        verified += 1;
    }
    assert!(verified > 0);
    verified
}

fn check_optimization(info: &Json, optimization: &str) {
    assert_eq!(check_native(info), 2);
    assert_eq!(info["attempts"][0]["optimization"], optimization);
    assert!(info["attempts"][1]["optimization"].is_null());
    assert_eq!(info["attempts"][0]["ranks"], info["attempts"][1]["ranks"]);
}

#[test]
fn latency_compares_verified_native_models_over_identical_rows() {
    let temp = Dir::new("learn-native-selection");
    let out = temp.path().join("winner");
    success(learn(
        &fixture(&temp),
        &[TONE, &["--architecture", "auto", "--selection", "native"]].concat(),
        &out,
    ));
    let info = report(&out, "tone::exact", "tone::preview");
    assert!(check_native(&info) >= 2);
    let winner = info["selected_attempt"].as_u64().unwrap() as usize;
    let trial = info["model"]["selected_trial"].as_u64().unwrap() as usize;
    assert_eq!(
        info["model"]["trials"][trial]["rank"],
        info["attempts"][winner]["ranks"][0]
    );
    for attempt in info["attempts"].as_array().unwrap() {
        if attempt["accepted"] == true {
            assert_eq!(attempt["native"]["rows"], 256);
        }
    }
    success(kamotsu(&out, &["test", "--native"]));
}

pub(super) fn array(xs: &[i128], t: IntTy) -> Value {
    Value::Array(xs.iter().map(|&x| Value::int(x, t)).collect())
}

pub(super) fn check(pkg: &Path, module: &str, cases: Vec<(Vec<Value>, Value)>) {
    let library = kamotsu::load(pkg).unwrap();
    let program = library.program();
    let interpreter = Interpreter::new(program).unwrap();
    let id = program
        .fns
        .iter()
        .position(|f| f.name == QName::new(module, "preview"))
        .unwrap();
    for (args, expected) in cases {
        let run = interpreter
            .run_function(FnId(id as u32), &args, &[], &mut std::io::sink())
            .unwrap();
        assert!(run.contracts_ok(), "{module} {run:?}");
        assert_eq!(run.outcome, Outcome::Returned(expected));
    }
}

#[test]
fn ordered_slice_fold_distinguishes_permutations_and_keeps_the_length_guard() {
    let temp = Dir::new("learn-order");
    let root = temp.path();
    let out = root.join("out");
    super::copy_package(&repo().join("examples/learn-shapes"), root);
    fs::write(
        root.join("src/samples.mkt"),
        r#"
pub fn drops(xs: &[u8]) -> u32 {
    if xs.len() > 4096 { return 0; }
    let mut i: usize = 0;
    let mut count: u32 = 0;
    while i < xs.len()
        invariant i <= xs.len()
        invariant count <= i
        decreases xs.len() - i
    {
        if i > 0 && xs[i - 1] > xs[i] { count = count + 1; }
        i = i + 1;
    }
    count
}
pub fn preview(xs: &[u8]) -> u32 { drops(&xs) }
"#,
    )
    .unwrap();
    fs::write(
        root.join("src/samples.spec.mkt"),
        r#"
pub fn drops(xs: &[u8]) -> u32
    ensures result <= xs.len()
    ensures xs.len() > 4096 ==> result == 0;
pub fn preview(xs: &[u8]) -> u32
    ensures result <= xs.len()
    ensures xs.len() > 4096 ==> result == 0;
example drops([]) admits 0;
example drops([1,0]) forbids 3;
example preview([]) admits 0;
example preview([1,0]) forbids 3;
"#,
    )
    .unwrap();
    let mut inputs = vec![vec![2, 3, 0, 2]];
    for n in 0..=4 {
        for mask in 0..(1 << n) {
            inputs.push((0..n).map(|i| (mask >> i) & 1).collect());
        }
    }
    fs::write(
        root.join("inputs.json"),
        serde_json::to_vec(&inputs).unwrap(),
    )
    .unwrap();
    success(learn(
        root,
        &[
            "--item",
            "samples::drops",
            "--as",
            "samples::preview",
            "--inputs",
            "inputs.json",
            "--max-error",
            "0",
            "--selection",
            "static",
            "--architecture",
            "fold",
        ],
        &out,
    ));
    let info = report(&out, "samples::drops", "samples::preview");
    assert_eq!(info["model"]["architecture"], "fold");
    assert_eq!(info["model"]["family"], "affine");
    assert_eq!(info["model"]["encoder"], "sequence");
    assert_eq!(info["model"]["active_features"], json!(["drops"]));
    assert_eq!(info["validation"]["exact"], inputs.len());
    assert_eq!(info["proof"]["assumptions"], 0);
    same_file(root, &out, "src/samples.spec.mkt");
    check(
        &out,
        "samples",
        [
            (vec![1, 1, 1, 1, 0, 0, 0, 0], 1),
            ([1, 0].repeat(4), 4),
            ([255, 0].repeat(2048), 2048),
            ([255, 0].repeat(2049), 0),
        ]
        .map(|(xs, y)| (vec![array(&xs, IntTy::U8)], Value::int(y, IntTy::U32)))
        .into(),
    );
}

#[test]
fn compose_sequences_graphs_and_a_deep_network_then_run_unseen_cases() {
    let temp = Dir::new("learn-shapes");
    let examples = repo().join("examples/learn-shapes");
    let mut pkg = examples.clone();
    for (module, name, filename, encoder, features) in [
        (
            "samples",
            "energy",
            "sequences.json",
            "sequence",
            json!(["length", "sum"]),
        ),
        (
            "network",
            "influence",
            "graphs.json",
            "graph",
            json!(["root_value", "out_degree", "in_sum"]),
        ),
    ] {
        let item = format!("{module}::{name}");
        let target = format!("{module}::preview");
        let out = temp.path().join(module);
        success(learn(
            &pkg,
            &[
                "--item",
                &item,
                "--as",
                &target,
                "--max-error",
                "0",
                "--inputs",
                examples.join(filename).to_str().unwrap(),
                "--architecture",
                "affine",
            ],
            &out,
        ));
        let info = report(&out, &item, &target);
        if module == "network" {
            check_optimization(&info, "fused-reductions");
        } else {
            check_native(&info);
        }
        assert_eq!(info["validation"]["sampling"], "provided");
        assert!(info["validation"]["inputs_digest"].is_string());
        assert_eq!(info["validation"]["exhaustive"], false);
        assert_eq!(info["validation"]["exact"], 16);
        assert_eq!(info["model"]["encoder"], encoder);
        assert_eq!(info["model"]["active_features"], features);
        same_file(&pkg, &out, &format!("src/{module}.spec.mkt"));
        pkg = out;
    }
    let out = temp.path().join("composed");
    success(learn(
        &pkg,
        &[
            "--item",
            "channels::brightest",
            "--as",
            "channels::preview",
            "--max-error",
            "0",
            "--architecture",
            "auto",
            "--samples",
            "1024",
        ],
        &out,
    ));
    let info = report(&out, "channels::brightest", "channels::preview");
    assert_eq!(info["model"]["family"], "deep");
    assert!(info["model"]["layers"].as_array().unwrap().len() >= 2);
    assert_eq!(info["validation"]["exact"], 1024);
    check_native(&info);
    success(kamotsu(&out, &["fmt", "--check"]));
    success(kamotsu(&out, &["test", "--native"]));
    use IntTy::{U32, U8};
    check(
        &out,
        "samples",
        [0, 1, 23, 97, 4096, 4097]
            .map(|n| {
                let expected = if n > 4096 { 0 } else { n as i128 * 23 };
                (vec![array(&vec![7; n], U8)], Value::int(expected, U32))
            })
            .into(),
    );
    let graph = |nodes: &[i128], src: &[i128], dst: &[i128], root, y| {
        (
            vec![
                array(nodes, U8),
                array(src, U32),
                array(dst, U32),
                Value::int(root, U32),
            ],
            Value::int(y, U32),
        )
    };
    check(
        &out,
        "network",
        vec![
            // A cycle, parallel edges and a self-loop. Sum 3 + 3 + 11, out-degree 2.
            graph(&[3, 11, 31], &[0, 0, 1, 1], &[1, 1, 0, 1], 1, 41),
            graph(&[3, 11, 31], &[0, 0, 1, 1], &[1, 1, 0, 1], 2, 62),
            graph(&[], &[], &[], 0, 0),
            graph(&[9], &[0], &[], 0, 0),
            graph(&[9], &[0], &[1], 0, 0),
            graph(&[9], &[1], &[0], 0, 0),
            graph(&[9], &[], &[], 1, 0),
            graph(&[9], &vec![0; 4097], &vec![0; 4097], 0, 0),
        ],
    );
    check(
        &out,
        "channels",
        [[19, 18, 7], [4, 82, 0], [0, 7, 88], [5, 5, 4]]
            .map(|rgb| {
                (
                    rgb.map(|x| Value::int(x, U8)).into(),
                    Value::int(*rgb.iter().max().unwrap(), U8),
                )
            })
            .into(),
    );
}

#[test]
fn linked_records_compare_guarded_and_direct_implementations() {
    let temp = Dir::new("learn-linked");
    let pkg = repo().join("examples/learn-recursive");
    let out = temp.path().join("learned");
    success(learn(
        &pkg,
        &[
            "--item",
            "history::score",
            "--as",
            "history::preview",
            "--max-error",
            "0",
            "--architecture",
            "affine",
            "--inputs",
            pkg.join("histories.json").to_str().unwrap(),
        ],
        &out,
    ));
    let info = report(&out, "history::score", "history::preview");
    check_optimization(&info, "direct-fields");
    assert_eq!(info["model"]["encoder"], "recursive");
    assert_eq!(info["validation"]["exact"], 12);
    // The sealed examples include a four-node history beyond the training depth.
    success(kamotsu(&out, &["test", "--native"]));
    same_file(&pkg, &out, "src/history.spec.mkt");
}

#[test]
fn malformed_dynamic_inputs_do_not_publish_a_model() {
    let temp = Dir::new("learn-invalid-shapes");
    let out = temp.path().join("out");
    let inputs = temp.path().join("inputs.json");
    let one = json!({"nodes":[0],"edges":[],"root":0});
    for (pkg, item, target, data) in [
        (
            "learn-shapes",
            "samples::energy",
            "samples::preview",
            json!([[], [256]]),
        ),
        (
            "learn-shapes",
            "samples::energy",
            "samples::preview",
            json!([[], vec![0; 4097]]),
        ),
        (
            "learn-shapes",
            "network::influence",
            "network::preview",
            json!([one,{"nodes":[0],"edges":[[0,1]],"root":0}]),
        ),
        (
            "learn-shapes",
            "network::influence",
            "network::preview",
            json!([one,{"nodes":[7],"edges":[],"root":1}]),
        ),
        (
            "learn-shapes",
            "network::influence",
            "network::preview",
            json!([one,{"nodes":[7],"edges":[[0]],"root":0}]),
        ),
        (
            "learn-recursive",
            "history::score",
            "history::preview",
            json!([{"value":0,"tail":null},{"value":5,"tail":{}}]),
        ),
    ] {
        fs::write(&inputs, serde_json::to_vec(&data).unwrap()).unwrap();
        let run = learn(
            &repo().join("examples").join(pkg),
            &[
                "--item",
                item,
                "--as",
                target,
                "--max-error",
                "0",
                "--inputs",
                inputs.to_str().unwrap(),
            ],
            &out,
        );
        assert!(run.has_error("K0603"), "{}", run.summary());
        assert!(!out.exists());
    }
}

#[test]
fn binary_tree_features_distinguish_left_from_right() {
    let temp = Dir::new("learn-tree");
    let pkg = repo().join("examples/learn-tree");
    let out = temp.path().join("learned");
    success(learn(
        &pkg,
        &[
            "--item",
            "tree::score",
            "--as",
            "tree::preview",
            "--max-error",
            "0",
            "--architecture",
            "affine",
            "--inputs",
            pkg.join("trees.json").to_str().unwrap(),
        ],
        &out,
    ));
    let info = report(&out, "tree::score", "tree::preview");
    check_optimization(&info, "direct-fields");
    assert_eq!(info["model"]["encoder"], "recursive");
    assert_eq!(
        info["model"]["active_features"],
        json!(["root.value", "root.left.value", "root.right.value"])
    );
    assert_eq!(info["validation"]["exact"], 16);
    success(kamotsu(&out, &["test", "--native"]));
    same_file(&pkg, &out, "src/tree.spec.mkt");
}

#[test]
fn signed_vectors_use_only_endpoints_and_handle_empty_inputs() {
    let temp = Dir::new("learn-vector");
    let pkg = repo().join("examples/learn-recursive");
    let out = temp.path().join("learned");
    success(learn(
        &pkg,
        &[
            "--item",
            "window::drift",
            "--as",
            "window::preview",
            "--max-error",
            "0",
            "--architecture",
            "affine",
            "--samples",
            "256",
        ],
        &out,
    ));
    let info = report(&out, "window::drift", "window::preview");
    check_optimization(&info, "endpoints");
    assert_eq!(info["validation"]["sampling"], "generated");
    assert_eq!(info["model"]["active_features"], json!(["first", "last"]));
    assert_eq!(info["validation"]["exact"], 256);
    assert!(!fs::read_to_string(out.join("src/window.mkt"))
        .unwrap()
        .contains("while "));
    check(
        &out,
        "window",
        [
            (vec![], 0),
            (vec![-124], 0),
            (vec![-128, 0, 127], 255),
            (vec![127, 3, 2, -128], -255),
        ]
        .map(|(xs, y)| {
            let n = xs.len() as u64;
            (
                vec![Value::Vec(
                    xs.into_iter().map(|x| Value::int(x, IntTy::I8)).collect(),
                    n,
                )],
                Value::int(y, IntTy::I16),
            )
        })
        .into(),
    );
}

#[test]
fn missing_native_tools_stop_publication_unless_static_selection_is_requested() {
    let temp = Dir::new("learn-no-compiler");
    let pkg = repo().join("examples/learn-shapes");
    let out = temp.path().join("learned");
    let samples = pkg.join("sequences.json");
    let try_mode = |mode| {
        super::common::kamotsu_env(
            &pkg,
            &[
                "learn",
                "--item",
                "samples::energy",
                "--as",
                "samples::preview",
                "--max-error",
                "0",
                "--inputs",
                samples.to_str().unwrap(),
                "--architecture",
                "affine",
                "--selection",
                mode,
                "--out",
                out.to_str().unwrap(),
            ],
            &[
                ("PATH", temp.path().to_str().unwrap()),
                ("KAMOTSU_EVIDENCE_CACHE", "off"),
            ],
        )
    };
    let failure = try_mode("native");
    assert_eq!(failure.code, 3, "{}", failure.summary());
    assert!(failure.has_error("K0603"));
    assert!(!out.exists());
    success(try_mode("static"));
    let info = report(&out, "samples::energy", "samples::preview");
    assert_eq!(info["selection"], "static");
    assert!(info["attempts"][0].get("native").is_none());
}

#[test]
fn two_hops_distinguish_graphs_with_identical_root_neighborhoods() {
    let temp = Dir::new("learn-message-passing");
    let pkg = repo().join("examples/learn-graph");
    let out = temp.path().join("fitted");
    let data = pkg.join("graphs.json");
    let args = &[
        "--item",
        "paths::signal",
        "--as",
        "paths::preview",
        "--max-error",
        "0",
        "--inputs",
        data.to_str().unwrap(),
    ][..];
    let too_short = learn(
        &pkg,
        &[args, &["--architecture", "gnn", "--hops", "1"]].concat(),
        &out,
    );
    assert!(too_short.has_error("K0603"), "{}", too_short.summary());
    assert!(!out.exists());
    success(learn(
        &pkg,
        &[args, &["--architecture", "auto", "--hops", "2"]].concat(),
        &out,
    ));
    let info = report(&out, "paths::signal", "paths::preview");
    check_native(&info);
    assert_eq!(info["model"]["family"], "gnn");
    assert_eq!(info["model"]["hops"], 2);
    assert_eq!(info["model"]["layers"].as_array().unwrap().len(), 2);
    assert_eq!(info["validation"]["max_error"], 0);
    same_file(&pkg, &out, "src/paths.spec.mkt");
    success(kamotsu(&out, &["test", "--native"]));
    use IntTy::{U32, U8};
    let graph = |nodes: &[i128], src: &[i128], dst: &[i128], root, y| {
        (
            vec![
                array(nodes, U8),
                array(src, U32),
                array(dst, U32),
                Value::int(root, U32),
            ],
            Value::int(y, U8),
        )
    };
    check(
        &out,
        "paths",
        vec![
            graph(&[114, 5, 7, 69], &[0, 1], &[1, 2], 2, 87),
            graph(&[114, 5, 7, 69], &[3, 1], &[1, 2], 2, 42),
            graph(&[114, 5, 7, 69], &[3, 1, 1], &[1, 2, 2], 2, 84),
            graph(&[0, 255, 0], &[1, 1, 0], &[0, 0, 2], 2, 255),
            // Exercise the larger workspace with an isolated root, then
            // with the only incoming edge last and with an invalid suffix.
            graph(&[40; 65], &[1, 2], &[2, 3], 64, 0),
            graph(&[40; 65], &[1, 2], &[2, 64], 64, 48),
            graph(&[40; 65], &[2, 65], &[64, 3], 64, 0),
            graph(&[114, 5, 7], &[4], &[1], 2, 0),
            graph(&[], &[], &[], 0, 0),
            graph(&[9], &[0], &[], 0, 0),
        ],
    );
}

#[test]
fn four_hops_relay_a_reading_on_unseen_chains_and_cycles() {
    let temp = Dir::new("learn-relay");
    let pkg = repo().join("examples/learn-relay");
    let data = pkg.join("graphs.json");
    let out = temp.path().join("fitted");
    let train = |hops: &str| {
        learn(
            &pkg,
            &[
                "--item",
                "relay::signal",
                "--as",
                "relay::preview",
                "--architecture",
                "gnn",
                "--inputs",
                data.to_str().unwrap(),
                "--max-error",
                "0",
                "--hops",
                hops,
            ],
            &out,
        )
    };
    let short = train("3");
    assert!(short.has_error("K0603"), "{}", short.summary());
    assert!(!out.exists());
    success(train("4"));
    let info = report(&out, "relay::signal", "relay::preview");
    check_native(&info);
    assert_eq!(info["model"]["hops"], 4);
    assert_eq!(info["validation"]["exact"], 12);
    same_file(&pkg, &out, "src/relay.spec.mkt");
    success(kamotsu(&out, &["test", "--native"]));
    use IntTy::{U32, U8};
    check(
        &out,
        "relay",
        vec![
            (
                vec![
                    array(&[8, 33, 67, 1, 4, 9], U8),
                    array(&[5, 4, 3, 2, 1], U32),
                    array(&[4, 3, 2, 1, 0], U32),
                    Value::int(0, U32),
                ],
                Value::int(4, U8),
            ),
            (
                vec![
                    array(&[1, 13, 2], U8),
                    array(&[0, 1, 2], U32),
                    array(&[1, 2, 0], U32),
                    Value::int(2, U32),
                ],
                Value::int(13, U8),
            ),
        ],
    );
}

#[test]
fn shared_tree_rule_handles_unseen_depth_and_both_branches() {
    let temp = Dir::new("learn-fold");
    let pkg = repo().join("examples/learn-fold");
    let out = temp.path().join("learned");
    let inputs = pkg.join("trees.json");
    success(learn(
        &pkg,
        &[
            "--item",
            "tree::score",
            "--as",
            "tree::preview",
            "--architecture",
            "auto",
            "--inputs",
            inputs.to_str().unwrap(),
            "--max-error",
            "0",
        ],
        &out,
    ));
    let info = report(&out, "tree::score", "tree::preview");
    check_native(&info);
    assert_eq!(info["model"]["family"], "fold");
    assert!(
        info["model"]["training_nodes"].as_u64().unwrap()
            > info["validation"]["inputs"].as_u64().unwrap()
    );
    assert_eq!(info["model"]["subtree_max_error"], 0);
    assert_eq!(info["validation"]["max_error"], 0);
    let generated = fs::read_to_string(out.join("src/tree.mkt")).unwrap();
    let preview = generated.split("pub fn preview").nth(1).unwrap();
    assert!(preview.contains("decreases remaining"));
    assert!(!preview.contains("score("));
    same_file(&pkg, &out, "src/tree.spec.mkt");
    success(kamotsu(&out, &["fmt", "--check"]));
    success(kamotsu(&out, &["test", "--native"]));
    let lib = kamotsu::load(&out).unwrap();
    let f = lib
        .program()
        .fns
        .iter()
        .find(|f| f.name == QName::new("tree", "preview"))
        .unwrap();
    let makoto_core::Ty::Struct(id) = f.locals[f.params[0].local.index()].ty else {
        panic!("tree")
    };
    let node = |val, left: Option<Value>, right: Option<Value>| {
        let child = |x: Option<Value>| Value::Option(x.map(|v| Box::new(Value::Box(Box::new(v)))));
        Value::Struct(
            id,
            vec![Value::int(val, IntTy::U8), child(left), child(right)],
        )
    };
    // Run the actual learned helper with contracts enabled, well beyond
    // the regular interpreter's 2,000-call limit. Only the last node
    // contributes, so truncating either branch changes the answer.
    let mut path = node(137, None, None);
    for i in 1..16_384 {
        path = if i % 2 == 0 {
            node(0, Some(path), None)
        } else {
            node(0, None, Some(path))
        };
    }
    let input = makoto_interp::TreeInput::new(path);
    let program = lib.program();
    let interp = Interpreter::new(program).unwrap();
    for item in ["score", "preview"] {
        let index = program
            .fns
            .iter()
            .position(|f| f.name == QName::new("tree", item))
            .unwrap();
        let run = interp
            .run_function(
                FnId(index as u32),
                std::slice::from_ref(input.value()),
                &[],
                &mut std::io::sink(),
            )
            .unwrap();
        assert!(run.contracts_ok());
        assert_eq!(run.outcome, Outcome::Returned(Value::int(137, IntTy::U8)));
    }
    let mut deep = node(1, None, None);
    for i in 0..24 {
        let leaf = Some(node(2, None, None));
        deep = if i % 2 == 0 {
            node(1, Some(deep), leaf)
        } else {
            node(1, leaf, Some(deep))
        };
    }
    check(
        &out,
        "tree",
        vec![
            (vec![deep.clone()], Value::int(73, IntTy::U8)),
            (
                vec![node(200, Some(deep), None)],
                Value::int(255, IntTy::U8),
            ),
        ],
    );
}

#[test]
fn explicit_fold_accepts_training_trees_beyond_the_fixed_path_limit() {
    let temp = Dir::new("learn-fold-training");
    let pkg = repo().join("examples/learn-fold");
    let out = temp.path().join("learned");
    let mut rows: Vec<Json> =
        serde_json::from_slice(&fs::read(pkg.join("trees.json")).unwrap()).unwrap();
    let mut branch = Json::Null;
    for i in 0..18 {
        branch = if i % 2 == 0 {
            json!({"value":2,"left":branch,"right":null})
        } else {
            json!({"value":3,"left":null,"right":branch})
        };
    }
    rows.push(branch);
    let file = temp.path().join("trees.json");
    fs::write(&file, serde_json::to_vec(&rows).unwrap()).unwrap();
    let args = &[
        "--item",
        "tree::score",
        "--as",
        "tree::preview",
        "--inputs",
        file.to_str().unwrap(),
        "--max-error",
        "0",
        "--selection",
        "static",
    ][..];
    let bounded = learn(&pkg, &[args, &["--architecture", "affine"]].concat(), &out);
    assert!(bounded.has_error("K0603"));
    assert!(!out.exists());
    success(learn(
        &pkg,
        &[args, &["--architecture", "fold"]].concat(),
        &out,
    ));
    let info = report(&out, "tree::score", "tree::preview");
    assert_eq!(info["model"]["training_nodes"], 126);
    assert_eq!(info["validation"]["exact"], 33);
}

#[test]
fn incompatible_structured_modes_and_invalid_hops_are_rejected() {
    let temp = Dir::new("learn-bad-architecture");
    let pkg = repo().join("examples/learn-shapes");
    let out = temp.path().join("unpublished");
    let args = &[
        "--item",
        "samples::energy",
        "--as",
        "samples::preview",
        "--max-error",
        "0",
        "--samples",
        "16",
    ][..];
    for extra in [
        &["--architecture", "fold", "--hidden-width", "2"][..],
        &["--architecture", "gnn"],
        &["--hops", "2"],
        &["--hidden-width", "2"],
    ] {
        let run = learn(&pkg, &[args, extra].concat(), &out);
        assert!(run.has_error("K0603"));
        assert!(!out.exists());
    }
}
