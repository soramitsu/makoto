//! Compare the checked teacher, the fitted predictions and both emitted
//! implementations. Timing and proof replay are separate from these tests.
use super::*;
use crate::commands::learn::options::Source;
use crate::commands::learn::{function, replace_body, Fit, Options, WorkDir};
use makoto_core::QName;
use std::{fs, path::Path};

fn options(item: &str, target: &str, input: &Path, flags: &[&str]) -> Options {
    let args = [
        "--item",
        item,
        "--as",
        target,
        "--inputs",
        input.to_str().unwrap(),
        "--max-error",
        "0",
    ];
    Options::parse(
        &args
            .iter()
            .chain(flags)
            .map(|s| s.to_string())
            .collect::<Vec<_>>(),
    )
    .unwrap()
}

fn teacher_name(options: &Options) -> &QName {
    let Source::Teacher(name) = &options.source else {
        unreachable!()
    };
    name
}

fn compare(
    example: &str,
    item: &str,
    target: &str,
    inputs: &str,
    flags: &[&str],
) -> (Json, Json, Option<&'static str>) {
    let examples = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples");
    let root = examples.join(format!("learn-{example}"));
    let opts = options(item, target, &root.join(inputs), flags);
    let functions = |p: &Program| {
        [teacher_name(&opts), &opts.target].map(|name| function(p, name, &opts.task).unwrap())
    };
    let package = crate::load(&root).unwrap();
    let p = package.program();
    let [teacher, preview] = functions(p);
    let fit = Fit::new(p, teacher, preview, &opts).unwrap_or_else(|e| panic!("{example}: {e}"));
    let Fit::Structured(fitted) = &fit else {
        panic!("expected structured fit")
    };
    let model = fit.model(&[0]);
    let count = model["observations"].as_u64().unwrap() as usize;
    let benchmark = fitted.benchmark_inputs();
    assert!(benchmark.len() <= count.min(64));
    assert_eq!(benchmark.first(), fitted.arguments.first());
    assert_eq!(benchmark.last(), fitted.arguments.last());
    assert!(fit.choices(true).contains(&vec![0]));
    assert_eq!(
        model["trials"][model["selected_trial"].as_u64().unwrap() as usize]["rank"],
        0
    );
    let optimization = fit.optimization(&[0], true);
    let scratch = WorkDir::create(&std::env::temp_dir()).unwrap();
    let dir = scratch.path();
    let module = &opts.target.module;
    let path = format!("src/{module}.mkt");
    fs::create_dir(dir.join("src")).unwrap();
    for file in ["Kamotsu.toml".to_owned(), format!("src/{module}.spec.mkt")] {
        fs::copy(root.join(&file), dir.join(file)).unwrap();
    }
    let original = fs::read(root.join(&path)).unwrap();
    let replay = |optimized| {
        let source = replace_body(
            &original,
            &opts.target,
            &teacher_name(&opts).name,
            &fit,
            &[0],
            optimized,
        )
        .unwrap();
        fs::write(dir.join(&path), source).unwrap();
        let generated = crate::load(dir).unwrap();
        let p = generated.program();
        let [a, b] = functions(p);
        let report = fit.validate(p, a, b, &[0]).unwrap();
        assert_eq!(report["exact"], count, "{example}");
        assert_eq!(report["max_error"], 0);
        assert_eq!(report["exact_coordinates"], report["coordinates"]);
        report
    };
    let report = replay(false);
    if optimization.is_some() {
        assert_ne!(fitted.body(0, false), fitted.body(0, true));
        let optimized = replay(true);
        for key in [
            "inputs_digest",
            "exact_coordinates",
            "output_rows",
            "empty_outputs",
        ] {
            assert_eq!(report[key], optimized[key], "{example} {key}");
        }
    }
    (model, report, optimization)
}

const FOLD: &[&str] = &["--architecture", "fold", "--hidden-width", "2"];
const GRAPH: &[&str] = &[
    "--architecture",
    "gnn",
    "--hops",
    "1",
    "--hidden-width",
    "1",
];

#[test]
fn tree_fits_distinguish_subtree_labels_from_root_and_postorder_outputs() {
    let inputs = "../learn-hidden-fold/trees.json";
    let (model, report, _) = compare("hidden-fold", "tree::score", "tree::preview", inputs, FOLD);
    assert_eq!(model["encoder"], "hidden-fold");
    assert_eq!(model["training_nodes"], 146);
    assert_eq!(model["subtree_max_error"], 0);
    assert_eq!(report["exact"], 40);
    for (item, target, channels, nodes) in [
        ("tree::totals", "tree::root", 2, false),
        ("tree::scores", "tree::each", 1, true),
        ("tree::labels", "tree::both", 2, true),
    ] {
        let (model, report, optimization) = compare("tree-outputs", item, target, inputs, FOLD);
        assert_eq!(model["output_channels"], channels);
        assert_eq!(model["subtree_max_error"], 0);
        assert_eq!(model["variable_length"], nodes);
        if nodes {
            assert_eq!(model["output_order"], "postorder");
            assert_eq!(optimization, Some("reserve-tree-output"));
            assert_eq!(report["coordinates"], 146 * channels);
        } else {
            assert_eq!(model["output_scope"], "root");
            assert_eq!(report["coordinates"], 40 * channels);
        }
    }
}

#[test]
fn fixed_and_owned_graph_outputs_count_only_live_vertices() {
    let flags = &[
        "--architecture",
        "gnn",
        "--hops",
        "2",
        "--hidden-width",
        "2",
    ];
    let (root, report, _) = compare(
        "outputs",
        "flow::at",
        "flow::preview",
        "../learn-hidden/graphs.json",
        flags,
    );
    assert_eq!(root["output_scope"], "root");
    assert_eq!(report["coordinates"], 48 * 2);
    for (example, variant, owned) in [
        ("outputs", "direct-output-scatter", false),
        ("variable-graph", "compact-node-buffers", true),
    ] {
        let (model, report, optimization) = compare(
            example,
            "flow::nodes",
            "flow::all",
            "../learn-outputs/nodes.json",
            flags,
        );
        assert_eq!(model["output_scope"], "nodes");
        assert_eq!(model["variable_length"], owned);
        assert_eq!(optimization, Some(variant));
        if !owned {
            assert_eq!(model["output_fields"], json!(["have", "want"]));
        }
        // The same 261 vertices are observed even with 64 slots per array.
        assert_eq!(report["coordinates"], 261 * 2);
    }
}

fn decode(example: &str, tree: bool, extra: &[&str]) -> (Json, Json) {
    let (item, target, flags) = if tree {
        ("tree::labels", "tree::both", FOLD)
    } else {
        ("flow::incoming", "flow::amounts", GRAPH)
    };
    let (model, report, _) = compare(
        example,
        item,
        target,
        "inputs.json",
        &[flags, extra].concat(),
    );
    assert_eq!(report["exact_lengths"], report["inputs"]);
    assert_eq!(
        report["coordinates"],
        report["output_rows"].as_u64().unwrap() * if tree { 2 } else { 1 }
    );
    (model, report)
}

#[test]
fn learned_output_counts_allow_skipped_and_repeated_rows() {
    for (example, tree, copies, rows) in
        [("length-graph", false, 1, 32), ("length-tree", true, 2, 48)]
    {
        let (model, report) = decode(example, tree, &["--output-length", "learned"]);
        assert_eq!(
            model["emission"],
            json!({"feature":0, "threshold":5, "below":0, "above":copies})
        );
        assert_eq!(report["output_rows"], rows);
        assert!(report["empty_outputs"].as_u64().unwrap() > 0);
    }
}

#[test]
fn a_flat_match_cannot_hide_rows_assigned_to_the_wrong_input() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/learn-length-graph");
    let opts = options(
        "flow::incoming",
        "flow::amounts",
        &root.join("inputs.json"),
        &[GRAPH, &["--output-length", "learned"]].concat(),
    );
    let package = crate::load(&root).unwrap();
    let p = package.program();
    let [teacher, target] =
        [teacher_name(&opts), &opts.target].map(|name| function(p, name, &opts.task).unwrap());
    let mut fit = Structured::train(p, teacher, target, &opts.task)
        .unwrap()
        .unwrap();
    // The original target calls the teacher directly. Swap the empty and
    // single-row examples without changing a byte of the flat predictions.
    fit.validate(p, target, 0).unwrap();
    assert_eq!(&fit.lengths.as_ref().unwrap()[..2], &[0, 1]);
    fit.lengths.as_mut().unwrap().swap(0, 1);
    assert!(fit
        .validate(p, target, 0)
        .unwrap_err()
        .contains("output lengths"));
    fit.lengths.as_mut().unwrap().swap(0, 1);
    fit.models[0].expected[0] ^= 1;
    assert!(fit
        .validate(p, target, 0)
        .unwrap_err()
        .contains("structured predictions"));
}

#[test]
fn tree_sequences_respect_decoded_lengths_step_limits_and_early_stops() {
    for (example, mode, rows, empty) in [
        ("sequence-tree", "sequence", 759, 1),
        ("stream-tree", "stream", 1859, 1),
        ("predicate-tree", "predicate", 58, 10),
    ] {
        let (model, report) = decode(example, true, &["--output-length", mode]);
        assert_eq!(model["output_length"], mode);
        assert_eq!(model["decoder"]["kind"], "autoregressive");
        assert_eq!(report["output_rows"], rows);
        assert_eq!(report["empty_outputs"], empty);
    }
}

#[test]
fn graph_stopping_rules_test_before_emitting_and_keep_full_positions() {
    let (model, report) = decode("stop-graph", false, &["--output-length", "stop"]);
    assert_eq!(model["stop"]["before_emit"], true);
    assert_eq!(report["output_rows"], 603);
    assert_eq!(report["empty_outputs"], 6);
    let (learned, a) = decode("function-graph", false, &["--output-length", "function"]);
    let (provided, b) = decode("custom-stop", false, &["--stop-predicate", "flow::halt"]);
    assert_eq!(learned["function"]["index"], "usize");
    assert_eq!(learned["function"]["tree"]["no"]["test"]["offset"], 257);
    assert_eq!(provided["predicate"]["function"], "flow::halt");
    assert_eq!(a["output_rows"], 2404);
    for key in [
        "output_rows",
        "empty_outputs",
        "exact_lengths",
        "inputs_digest",
    ] {
        assert_eq!(a[key], b[key]);
    }
}
