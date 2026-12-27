//! Exercise the public POSIX launchers and recompute the report from raw pairs.
use super::*;
use serde_json::{json, Value};

const KAMOTSU: &str = env!("CARGO_BIN_EXE_kamotsu");

fn makotoc() -> PathBuf {
    std::env::var_os("MAKOTOC")
        .map(PathBuf::from)
        .unwrap_or_else(|| Path::new(KAMOTSU).with_file_name("makotoc"))
}

const BENCH_TOOLS: Prerequisite = Prerequisite {
    named: "makotoc, jq and clang",
    absent: "the graph benchmark tools are unavailable",
    hide: "KAMOTSU_TEST_WITHOUT_GRAPH_TOOLS",
    refusal: || {
        if !makotoc().is_file() {
            return Some("build makotoc alongside kamotsu or set MAKOTOC to its path".into());
        }
        ["jq", "clang"]
            .into_iter()
            .find(|tool| {
                !Command::new(tool)
                    .arg("--version")
                    .output()
                    .is_ok_and(|o| o.status.success())
            })
            .map(str::to_owned)
    },
};

// Nodes, edges, budget, total rows, longest output and number of empty graphs.
// Pin the original seeded workloads independently of the new generator.
type Shape = (u64, u64, u64, u64, u64, u64);
const TABLE: [Shape; 8] = [
    (1, 1, 0, 0, 0, 16),
    (1, 1, 1, 8, 1, 8),
    (8, 12, 3, 24, 3, 8),
    (8, 12, 257, 2056, 257, 8),
    (64, 4096, 8, 64, 8, 8),
    (4096, 0, 2048, 0, 0, 16),
    (4096, 4096, 512, 4096, 512, 8),
    (1, 1, 65537, 524296, 65537, 8),
];
const DURATION: [Shape; 8] = [
    (1, 1, 0, 0, 0, 16),
    (8, 12, 1, 12, 1, 4),
    (8, 12, 257, 3084, 257, 4),
    (8, 12, 513, 4350, 512, 4),
    (64, 4096, 512, 6144, 512, 4),
    (4096, 0, 1025, 0, 0, 16),
    (4096, 4096, 65536, 6144, 512, 4),
    (1, 1, 131073, 3354, 512, 7),
];
const PERIODIC: [Shape; 8] = [
    (1, 1, 0, 0, 0, 16),
    (8, 12, 1, 8, 1, 8),
    (8, 12, 257, 2056, 257, 8),
    (8, 12, 768, 5160, 765, 8),
    (64, 4096, 512, 3414, 512, 9),
    (4096, 0, 1025, 4112, 257, 0),
    (4096, 4096, 65536, 4973, 765, 9),
    (1, 1, 131073, 5568, 765, 8),
];

fn contexts(values: &[u8]) -> Value {
    json!(values.iter().map(|&v| [v]).collect::<Vec<_>>())
}

fn check_periodic(report: &Value) {
    assert_eq!(
        report["finite_domain"],
        json!({"inputs":352,"unseen":352,"output_rows":46632,"coordinates":46632})
    );
    assert_eq!(
        report["native_contexts"],
        json!({"total":256,"unseen_in_training":235,"outside_both_fixtures":230})
    );
    assert_eq!(
        report["training_contexts"],
        contexts(&[
            2, 4, 6, 8, 10, 12, 14, 16, 20, 24, 28, 38, 40, 52, 66, 80, 102, 130, 178, 222, 252
        ])
    );
    assert_eq!(
        report["proof_fixture_contexts"],
        contexts(&[0, 1, 3, 39, 251])
    );
    assert_eq!(report["fit"]["model"]["output_length"], "generalize");
    assert_eq!(
        report["fit"]["equivalence"]["method"],
        "exhaustive-interpreter-v1"
    );

    // Workloads use the same seed at each budget for a given graph size.
    for (row, (n, m, ..)) in report["workloads"].as_array().unwrap().iter().zip(PERIODIC) {
        let expected: &[u8] = match (n, m) {
            (1, 1) => &[17, 59, 115, 129, 147, 165, 185, 191, 237, 254],
            (8, 12) => &[11, 17, 93, 193, 239, 254, 255],
            (64, 4096) => &[17, 45, 47, 123, 159, 254, 255],
            (4096, 0) => &[0],
            (4096, 4096) => &[17, 101, 125, 193, 253, 254, 255],
            _ => unreachable!(),
        };
        assert_eq!(row["contexts"], contexts(expected));
    }
}

fn check_workload(row: &Value, (n, m, steps, total, longest, empty): Shape) {
    assert_eq!(row["graphs"], 16);
    assert_eq!(row["nodes"], n);
    assert_eq!(row["edges"], m);
    assert_eq!(row["steps"], steps);
    assert_eq!(row["output_rows"], total);
    assert_eq!(row["max_output_rows"], longest);
    assert_eq!(row["empty_outputs"], empty);
    let items = 16 * (65536 / (16 * (n + m) + total)).max(1);
    assert_eq!(row["items"], items);
    assert_eq!(row["first_side"], json!([0, 1]));
    let pairs: [[u64; 2]; 2] = serde_json::from_value(row["paired_batch_ns"].clone()).unwrap();
    assert!(pairs.iter().flatten().all(|&ns| ns > 0));
    let wins = pairs.iter().filter(|[a, b]| a > b).count();
    assert_eq!(row["learned_wins"], wins);
    // With two measured pairs each median is the mean of its two observations.
    // In particular, speedup is computed per pair before averaging.
    let [[a, b], [c, d]] = pairs.map(|pair| pair.map(|v| v as f64));
    for (field, expected) in [
        ("exact_ns_per_item", (a + c) / (2.0 * items as f64)),
        ("learned_ns_per_item", (b + d) / (2.0 * items as f64)),
        ("median_paired_speedup", (a / b + c / d) / 2.0),
    ] {
        let got = row[field].as_f64().unwrap();
        assert!((got - expected).abs() <= expected * 1e-12, "{field}: {row}");
    }
}

fn launch(example: &str, args: &[&str], trials: &str, success: bool) -> Value {
    let tmp = Dir::new(example);
    let file = tmp.path().join("graph report.json");
    let script = repo().join("examples").join(example).join("benchmark.sh");
    let output = Command::new(script)
        .current_dir(tmp.path())
        .args(["--kamotsu", KAMOTSU, "--makotoc"])
        .arg(makotoc().canonicalize().unwrap())
        .args(["--trials", trials, "--report"])
        .arg(&file)
        .args(args)
        .env("ELAN_HOME", tmp.path().join("absent-elan"))
        .env("KAMOTSU_EVIDENCE_CACHE", shared_cache())
        .output()
        .unwrap();
    assert_eq!(
        output.status.code(),
        Some(if success { 0 } else { 2 }),
        "{example} {args:?}: {}\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    );
    if !success {
        assert!(!file.exists());
        return Value::Null;
    }
    let report: Value = serde_json::from_slice(&fs::read(file).unwrap()).unwrap();
    assert_eq!(report["sender_pairs"], 65536);
    assert_eq!(report["fallback_checks"], 8);
    let table = example == "learn-function-table";
    assert_eq!(report["boundary_checks"], if table { 1792 } else { 768 });
    assert_eq!(report["fit"]["proof"]["assumptions"], 0);
    assert_eq!(report["fit"]["equivalence"]["status"], "proved");
    for field in ["learn_command_ns", "equivalence_replay_ns"] {
        assert!(report[field].as_u64().unwrap() > 0);
    }
    let workloads = report["workloads"].as_array().unwrap();
    let shapes = match example {
        "learn-function-table" => TABLE,
        "learn-generalize-graph" => PERIODIC,
        _ => DURATION,
    };
    assert_eq!(workloads.len(), shapes.len());
    for (row, shape) in workloads.iter().zip(shapes) {
        check_workload(row, shape);
    }
    report
}

#[test]
#[ignore = "requires the host native release tools, makotoc, jq and clang"]
fn graph_benchmark_reports() {
    require(&[&NATIVE_RELEASE_TOOLS, &BENCH_TOOLS]);
    launch("learn-function-table", &[], "3", false);
    launch("learn-custom-stop", &["--failures"], "2", false);
    launch(
        "learn-function-graph",
        &["--all-inputs", "--failures"],
        "2",
        false,
    );

    let table = launch("learn-function-table", &[], "2", true);
    assert_eq!(table["symbolic_fit_refused"], true);
    assert_eq!(
        table["finite_domain"],
        json!({"inputs":352,"unseen":352,"output_rows":8874})
    );
    assert_eq!(
        table["fit"]["equivalence"]["method"],
        "exhaustive-interpreter-v1"
    );

    let custom = launch("learn-custom-stop", &["--all-inputs"], "2", true);
    assert_eq!(
        custom["finite_domain"],
        json!({"inputs":204,"unseen":204,"output_rows":16835})
    );
    assert_eq!(
        custom["fit"]["model"]["predicate"]["function"],
        "flow::halt"
    );
    assert_eq!(custom["fit"]["equivalence"]["method"], "core-identity-v1");

    let graph = launch("learn-function-graph", &["--failures"], "2", true);
    assert_eq!(
        graph["finite_domain"],
        json!({"inputs":24,"unseen":23,"output_rows":532})
    );
    assert_eq!(
        graph["fit"]["equivalence"]["method"],
        "exhaustive-allocations-v1"
    );
    assert_eq!(graph["fit"]["equivalence"]["paths"], 56);

    check_periodic(&launch("learn-generalize-graph", &[], "2", true));
}

#[test]
fn graph_benchmark_requires_its_tools() {
    assert_qualifications(
        &["graph_bench::graph_benchmark_reports"],
        &[&NATIVE_RELEASE_TOOLS, &BENCH_TOOLS],
    );
}
