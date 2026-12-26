use super::super::numeric::{mark_columns, parameters};
use super::*;
use crate::native::WorkDir;
use makoto_learn::{Linear, Model, Tree};
use serde_json::json;

#[test]
fn exhaustive_fit_retries_when_the_cheapest_model_breaks_the_contract() {
    let (src, spec) = example("learn-general", "exposure");
    let base = ["--item", "exposure::band", "--as", "exposure::preview"];
    // Requesting the entire domain should switch to exhaustive enumeration.
    // A constant fits the error budget, but fails the exact band clauses.
    let args = [&base[..], &["--max-error", "3", "--samples", "256"]].concat();
    let report = exercise("exposure", &src, &spec, &args);
    let validation = &report["validation"];
    assert_eq!(validation["sampling"], "exhaustive");
    assert_eq!(validation["exhaustive"], true);
    assert_eq!(validation["exact"], 256);
    assert_eq!(validation["total_error"], 0);
    assert_eq!(report["attempts"][0]["accepted"], false);
    let model = &report["model"];
    assert_eq!(model["family"], "tree");
    assert_eq!(model["tree"]["feature"], 0);
    let selected = model["selected_trial"].as_u64().unwrap() as usize;
    assert_eq!(model["trials"][selected]["score"]["exact"], 256);
    assert_eq!(model["refit_rows"], 256);

    for family in ["constant", "scale"] {
        let args = [&base[..], &["--max-error", "0", "--architecture", family]].concat();
        rejected("exposure", &src, &spec, &args);
    }
}

#[test]
fn provided_rows_check_the_input_domain_and_replay_the_full_contract() {
    let (src, spec) = example("learn-general", "contrast");
    let dir = WorkDir::create(&std::env::temp_dir()).unwrap();
    let rows = dir.path().join("readings.json");
    let args = [
        "--item",
        "contrast::distance",
        "--as",
        "contrast::preview",
        "--max-error",
        "0",
        "--inputs",
        rows.to_str().unwrap(),
    ];
    for invalid in ["[", "[]", "[[0,0],[0,0]]", "[[0],[1]]", "[[0,0],[1,256]]"] {
        std::fs::write(&rows, invalid).unwrap();
        rejected("contrast", &src, &spec, &args);
    }
    // An affine function can match every supplied row on this side of the
    // diagonal. Proof replay must still check the other branch.
    std::fs::write(&rows, "[[0,0],[1,0],[2,1],[255,128]]").unwrap();
    let affine = [&args[..], &["--architecture", "affine"]].concat();
    rejected("contrast", &src, &spec, &affine);

    std::fs::write(
        &rows,
        "[[0,0],[1,0],[2,1],[255,128],[128,255],[0,255],[128,128],[255,255],[17,71],[3,1]]",
    )
    .unwrap();
    let relu = [&args[..], &["--architecture", "relu"]].concat();
    let report = exercise("contrast", &src, &spec, &relu);
    assert_eq!(report["model"]["family"], "relu");
    assert!(!report["model"]["hidden"].as_array().unwrap().is_empty());
    assert_eq!(report["validation"]["sampling"], "provided");
    assert_eq!(report["validation"]["exhaustive"], false);
    assert_eq!(report["validation"]["exact"], 10);
}

#[test]
fn generated_samples_reconstruct_signed_coordinates_and_a_boolean() {
    let src = r#"
pub fn swap(p: &Pair) -> Pair {
    Pair { coords: [p.coords[1], p.coords[0]], active: p.active }
}
pub fn preview(learn_input: &Pair) -> Pair { swap(&learn_input) }
"#;
    let spec = r#"
#[derive(Copy)]
pub struct Pair {
    pub coords: [i8; 2],
    pub active: bool,
}
pub fn swap(p: &Pair) -> Pair
    ensures result.coords[0] == p.coords[1]
    ensures result.coords[1] == p.coords[0]
    ensures result.active == p.active;
pub fn preview(learn_input: &Pair) -> Pair
    ensures result.coords[0] == learn_input.coords[1]
    ensures result.coords[1] == learn_input.coords[0]
    ensures result.active == learn_input.active;
example swap(Pair { coords: [2, 4], active: true }) admits Pair { coords: [4, 2], active: true };
example swap(Pair { coords: [2, 4], active: false }) forbids Pair { coords: [2, 4], active: false };
example preview(Pair { coords: [2, 4], active: true }) admits Pair { coords: [4, 2], active: true };
example preview(Pair { coords: [2, 4], active: false }) forbids Pair { coords: [4, 2], active: true };
"#;
    let args = [
        "--item",
        "pair::swap",
        "--as",
        "pair::preview",
        "--max-error",
        "0",
        "--optimize",
        "size",
    ];
    rejected("pair", src, spec, &args);
    let sampled = [&args[..], &["--samples", "128"]].concat();
    let report = exercise("pair", src, spec, &sampled);
    assert_eq!(report["model"]["family"], "product");
    let outputs = report["model"]["outputs"].as_array().unwrap();
    assert_eq!(outputs.len(), 3);
    assert_eq!(report["attempts"][0]["ranks"], json!([0, 0, 0]));
    assert_eq!(report["validation"]["sampling"], "generated");
    assert_eq!(report["validation"]["exhaustive"], false);
    assert_eq!(report["validation"]["exact"], 128);
}

#[test]
fn unique_empty_and_nonempty_results_allow_endpoint_only_code() {
    let (src, spec) = example("learn-recursive", "window");
    let args = [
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
    ];
    let report = exercise("window", &src, &spec, &args);
    assert_eq!(report["model"]["encoder"], "sequence");
    assert_eq!(report["model"]["active_features"], json!(["first", "last"]));
    assert_eq!(report["attempts"][0]["optimization"], "endpoints");
    assert_eq!(report["attempts"][0]["accepted"], true);
    assert!(report["validation"]["inputs_digest"].is_string());
    assert_eq!(report["validation"]["exact"], 256);
}

#[test]
fn feature_use_includes_hidden_units_and_tree_children() {
    let active = |model: &Model| {
        let mut used = [false; 3];
        mark_columns(model, &mut used);
        used
    };
    let linear = |weights| Linear { weights, bias: 0 };
    let deep = Model::Deep {
        layers: vec![vec![linear(vec![2, 0, 0])], vec![linear(vec![0, 0, 0, 3])]],
        readout: linear(vec![0, 0, 1, 0, 1]),
        divisor: 2,
    };
    assert_eq!(active(&deep), [true, false, true]);
    assert_eq!(
        parameters(&deep)["layers"][1][0]["weights"],
        json!([0, 0, 0, 3])
    );
    let relu = Model::Relu {
        linear: linear(vec![1, 0, 0]),
        hidden: vec![(linear(vec![0, -1, 0]), 2)],
        divisor: 1,
    };
    assert_eq!(active(&relu), [true, true, false]);
    let split = Tree::Split {
        feature: 1,
        threshold: 0,
        left: Box::new(Tree::Leaf(1)),
        right: Box::new(Tree::Split {
            feature: 2,
            threshold: 5,
            left: Box::new(Tree::Leaf(2)),
            right: Box::new(Tree::Leaf(3)),
        }),
    };
    let tree = Model::Tree(split.clone());
    assert_eq!(active(&tree), [false, true, true]);
    assert_eq!(parameters(&tree)["tree"]["right"]["right"], 3);
    let boosted = Model::Boosted {
        bias: -4,
        trees: vec![
            Tree::Split {
                feature: 0,
                threshold: 3,
                left: Box::new(Tree::Leaf(0)),
                right: Box::new(Tree::Leaf(-2)),
            },
            split,
        ],
    };
    assert_eq!(active(&boosted), [true; 3]);
    assert_eq!(parameters(&boosted)["bias"], -4);
    assert_eq!(parameters(&boosted)["trees"][0]["right"], -2);
    assert_eq!(parameters(&boosted)["trees"][1], parameters(&tree)["tree"]);
    assert_eq!(active(&Model::Constant(7)), [false; 3]);
    assert_eq!(parameters(&Model::Constant(7)), json!({"value": 7}));
}
