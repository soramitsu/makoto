use super::*;
use makoto_base::{digest, DigestKind};
use std::collections::BTreeSet;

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
