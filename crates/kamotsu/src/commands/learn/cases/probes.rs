use super::*;
use makoto_base::{digest, DigestKind};
use std::collections::BTreeSet;

#[test]
fn radial_probes_recover_both_edges_of_a_fourth_power_frame() {
    let (body, spec) = example("learn-radial", "frame");
    let args = [
        "--item",
        "frame::classify",
        "--as",
        "frame::preview",
        "--architecture",
        "radial",
        "--max-error",
        "0",
        "--probes",
        "96",
    ];
    let report = exercise("frame", &body, &spec, &args);
    let model = &report["model"];
    assert_eq!(model["family"], "radial");
    assert_eq!(model["degree"], 4);
    assert_eq!(model["center"], json!([104, 142]));
    assert_eq!(model["thresholds"], json!([3_111_696, 59_969_536]));
    assert_eq!(model["values"], json!([0, 1, 0]));

    let probes = &report["validation"]["probes"];
    assert_eq!(probes["policy"], "radial-v3");
    assert_eq!(probes["budget"], 96);
    let cuts: Vec<usize> = serde_json::from_value(probes["minimum_cuts"].clone()).unwrap();
    let remaining: Vec<usize> = serde_json::from_value(probes["remaining"].clone()).unwrap();
    assert!((2..=96).contains(&cuts.len()));
    let path = indices(&report, 65536, cuts.len());
    let checks = probes["checks"].as_array().unwrap();
    assert!(!checks.is_empty());
    for check in checks {
        let j = check["query"].as_u64().unwrap() as usize - 1;
        assert_eq!(check["index"], path[j]);
        assert_eq!(
            check["predicted"] != check["observed"],
            cuts[j] > cuts[j - 1]
        );
    }
    assert_eq!(remaining.len(), cuts.len());
    assert_eq!(cuts.first(), Some(&0));
    assert_eq!(cuts.last(), Some(&2));
    assert!(cuts.is_sorted());
    // More centers can become feasible when the minimum cut count rises.
    for (n, candidates) in cuts.windows(2).zip(remaining.windows(2)) {
        assert!(n[0] < n[1] || candidates[1] <= candidates[0]);
    }
}

#[test]
fn conic_probes_infer_a_rotated_ellipse_in_generated_source() {
    let (body, spec) = example("learn-conic", "rotated");
    let mut args = [
        "--item",
        "rotated::classify",
        "--as",
        "rotated::preview",
        "--architecture",
        "conic",
        "--max-error",
        "0",
        "--probes",
        "48",
    ];
    let report = exercise("rotated", &body, &spec, &args);
    let model = &report["model"];
    assert_eq!(model["family"], "conic");
    assert_eq!(model["weights"], json!([2, 1, 1]));
    assert_eq!(model["center"], json!([101, 146]));
    assert_eq!(model["threshold"], 6241);
    let probes = &report["validation"]["probes"];
    assert_eq!(probes["policy"], "conic-v1");
    assert_eq!(probes["stop"], "agreement");
    let n = probes["remaining"].as_array().unwrap().len();
    assert!((2..=48).contains(&n));
    indices(&report, 65536, n);
    *args.last_mut().unwrap() = "2";
    rejected("rotated", &body, &spec, &args);
}

#[test]
fn emitted_coordinates_are_checked_on_the_entire_diagonal_contract() {
    let (body, spec) = example("learn-geometry", "diagonal");
    let mut args = [
        "--item",
        "diagonal::classify",
        "--as",
        "diagonal::preview",
        "--architecture",
        "geometry",
        "--max-error",
        "0",
        "--probes",
        "24",
    ];
    let report = exercise("diagonal", &body, &spec, &args);
    assert_eq!(report["model"]["family"], "geometry");
    assert_eq!(
        report["model"]["coordinates"][0]["first"]["weights"],
        json!([1, 1])
    );
    assert_eq!(report["model"]["tree"]["threshold"], 237);
    let validation = &report["validation"];
    let probes = &validation["probes"];
    assert_eq!(probes["policy"], "projected-cuts-v1");
    assert_eq!(probes["budget"], 24);
    let measured = validation["inputs"].as_u64().unwrap() as usize;
    assert!((2..=24).contains(&measured));
    indices(&report, 65536, measured);
    *args.last_mut().unwrap() = "2";
    rejected("diagonal", &body, &spec, &args);
}

fn indices(report: &Value, pool: usize, budget: usize) -> Vec<usize> {
    let validation = &report["validation"];
    assert_eq!(validation["sampling"], "adaptive");
    assert_eq!(validation["exhaustive"], false);
    assert_eq!(validation["inputs"], budget);
    assert_eq!(validation["exact"], budget);
    assert_eq!(report["model"]["observations"], budget);
    assert_eq!(report["proof"]["assumptions"], 0);
    let probes = &validation["probes"];
    assert_eq!(probes["pool_size"], pool);
    let path: Vec<usize> = serde_json::from_value(probes["indices"].clone()).unwrap();
    assert_eq!(path.len(), budget);
    assert_eq!(path.iter().collect::<BTreeSet<_>>().len(), budget);
    assert!(path.iter().all(|&i| i < pool));
    path
}

#[test]
fn probing_a_byte_domain_still_requires_all_four_band_contracts() {
    let (src, spec) = example("learn-general", "exposure");
    let mut args = [
        "--item",
        "exposure::band",
        "--as",
        "exposure::preview",
        "--architecture",
        "tree",
        "--max-error",
        "0",
        "--probes",
        "32",
    ];
    let report = exercise("exposure", &src, &spec, &args);
    assert_eq!(report["model"]["family"], "tree");
    let path = indices(&report, 256, 32);
    for band in [0..32, 32..128, 128..208, 208..256] {
        assert!(path.iter().any(|i| band.contains(i)));
    }

    // Two labels fit a tree, but cannot establish all four exact bands.
    *args.last_mut().unwrap() = "2";
    rejected("exposure", &src, &spec, &args);
}

#[test]
fn probe_indices_replay_provided_records_in_measurement_order() {
    let (src, spec) = example("learn-general", "meter");
    let dir = WorkDir::create(&std::env::temp_dir()).unwrap();
    let file = dir.path().join("pixels.json");
    let mut args = [
        "--item",
        "meter::score",
        "--as",
        "meter::preview",
        "--architecture",
        "affine",
        "--max-error",
        "0",
        "--inputs",
        file.to_str().unwrap(),
        "--probes",
        "12",
    ];
    // Permute a 4 × 4 grid so sorted and original indices differ.
    let mut rows: Vec<_> = (0..16)
        .map(|i| (7 * i + 3) % 16)
        .map(|j| [85 * (j / 4), 85 * (j % 4)])
        .collect();
    fs::write(&file, serde_json::to_vec(&rows).unwrap()).unwrap();
    let report = exercise("meter", &src, &spec, &args);
    let path = indices(&report, rows.len(), 12);
    let selected: Vec<_> = path.iter().map(|&i| rows[i]).collect();
    let bytes = serde_json::to_vec(&selected).unwrap();
    assert_eq!(
        report["validation"]["rows_digest"],
        json!(digest(DigestKind::Source, &bytes))
    );

    // An oversized budget must fail without silently repeating rows.
    *args.last_mut().unwrap() = "17";
    rejected("meter", &src, &spec, &args);
    *args.last_mut().unwrap() = "12";

    // Type checking covers even the unqueried portion of the pool.
    let skipped = (0..rows.len()).find(|i| !path.contains(i)).unwrap();
    rows[skipped][0] = 256;
    fs::write(&file, serde_json::to_vec(&rows).unwrap()).unwrap();
    rejected("meter", &src, &spec, &args);
}

#[test]
fn generated_sequence_probes_keep_vectors_aligned_with_their_features() {
    let (src, spec) = example("learn-recursive", "window");
    let args = [
        "--item",
        "window::drift",
        "--as",
        "window::preview",
        "--architecture",
        "affine",
        "--max-error",
        "0",
        "--samples",
        "128",
        "--probes",
        "32",
    ];
    let report = exercise("window", &src, &spec, &args);
    indices(&report, 128, 32);
    assert_eq!(report["model"]["encoder"], "sequence");
    assert_eq!(report["model"]["active_features"], json!(["first", "last"]));
}
