use super::{edit, fixture, kamotsu, learn, report, same_file, success, Dir};
use std::fs;
use std::path::{Path, PathBuf};

fn reading_fixture(tmp: &Dir) -> PathBuf {
    let pkg = fixture(tmp);
    let manifest = pkg.join("Kamotsu.toml");
    edit(&manifest, r#"makoto = "0.1.0""#, r#"makoto = "0.2.0""#);
    edit(&manifest, "makoto-linear/3", "makoto-linear/4");
    fs::write(
        pkg.join("src/tone.spec.mkt"),
        r#"#[derive(Copy)]
pub struct Signal {
    pub level: u32,
    pub peak: u32,
}

#[derive(Copy)]
pub struct Reading {
    pub channels: [u8; 24],
    pub frame: u64,
    pub active: bool,
    pub history: Option<[u32; 2]>,
    pub signal: Signal,
}

pub fn exact(r: &Reading) -> u32
    ensures result == r.signal.level;

pub fn preview(r: &Reading) -> u32
    ensures result == r.signal.level;

spec fn reading(level: u32, history: Option<[u32; 2]>) -> Reading {
    Reading {
        channels: [255; 24], frame: 4294967297, active: true, history: history,
        signal: Signal { level: level, peak: 9 },
    }
}

example exact(reading(0, None)) admits 0;
example exact(reading(2147483649, Some([8, 9]))) forbids 1;
example preview(reading(0, None)) admits 0;
example preview(reading(2147483649, Some([8, 9]))) admits 2147483649;
example preview(reading(2147483649, Some([8, 9]))) forbids 9;
"#,
    )
    .unwrap();
    fs::write(
        pkg.join("src/tone.mkt"),
        "pub fn exact(r: &Reading) -> u32 { r.signal.level }\n\n\
         pub fn preview(r: &Reading) -> u32 { exact(&r) }\n",
    )
    .unwrap();
    pkg
}

#[test]
fn learns_a_nested_word_past_the_numeric_feature_limit() {
    let tmp = Dir::new("learn-bit-tree-record");
    let pkg = reading_fixture(&tmp);
    let args = [
        "--item",
        "tone::exact",
        "--as",
        "tone::preview",
        "--architecture",
        "bit-tree",
        "--max-error",
        "0",
        "--selection",
        "static",
    ];
    let out = tmp.path().join("fitted");
    let missing = learn(&pkg, &args, &out);
    assert_ne!(missing.code, 0, "{}", missing.summary());
    let message = format!(
        "{}\n{}",
        missing.summary(),
        missing.stderr.lines().next().unwrap_or("")
    );
    assert!(message.contains("--samples"), "{message}");
    assert!(!out.exists());

    success(learn(
        &pkg,
        &[&args[..], &["--samples", "512"]].concat(),
        &out,
    ));
    check_reading(&pkg, &out, "bit-tree", "bit-tree");
}

const SAMPLED: &[&str] = &[
    "--item",
    "tone::exact",
    "--as",
    "tone::preview",
    "--max-error",
    "0",
    "--samples",
    "512",
];

#[test]
fn automatic_search_prefers_an_affine_projection_on_a_wide_record() {
    let tmp = Dir::new("learn-auto-record");
    let pkg = reading_fixture(&tmp);
    for (name, extra) in [
        ("default", &[][..]),
        ("auto", &["--architecture", "auto"][..]),
    ] {
        let out = tmp.path().join(name);
        success(learn(&pkg, &[SAMPLED, extra].concat(), &out));
        check_reading(&pkg, &out, "auto", "affine");
    }
}

#[test]
fn discovery_learns_direct_wires_without_family_trials() {
    let tmp = Dir::new("learn-discover-record");
    let pkg = reading_fixture(&tmp);
    let out = tmp.path().join("discovered");
    success(learn(&pkg, &[SAMPLED, &["--discover"]].concat(), &out));
    check_reading(&pkg, &out, "discovered", "graph");
    let info = report(&out, "tone::exact", "tone::preview");
    assert_eq!(info["model"]["graph"]["nodes"], serde_json::json!([]));
    assert!(info["model"].get("trials").is_none());
}

#[test]
fn learned_representation_keeps_a_copied_field_whole() {
    let tmp = Dir::new("learn-representation-record");
    let pkg = reading_fixture(&tmp);
    let out = tmp.path().join("learned");
    success(learn(
        &pkg,
        &[SAMPLED, &["--learn-representation"]].concat(),
        &out,
    ));
    check_reading(&pkg, &out, "learned", "numeric-expansion");
    let info = report(&out, "tone::exact", "tone::preview");
    let model = &info["model"];
    assert_eq!(
        model["representation"]["axes"][0]["scales"],
        serde_json::json!([1])
    );
    for key in ["trials", "trees", "graph"] {
        assert!(model.get(key).is_none(), "{key}");
    }
}

#[test]
fn induction_learns_a_single_field_read_on_a_wide_record() {
    let tmp = Dir::new("learn-induce-record");
    let pkg = reading_fixture(&tmp);
    let out = tmp.path().join("induced");
    success(learn(&pkg, &[SAMPLED, &["--induce"]].concat(), &out));
    check_reading(&pkg, &out, "induced", "program");
    let info = report(&out, "tone::exact", "tone::preview");
    let model = &info["model"];
    assert_eq!(model["program"].as_array().unwrap().len(), 1);
    assert_eq!(model["ranking"], "size");
    assert!(model["cost_table_digest"].is_null());
    assert_eq!(model["search"]["fallbacks"], 0);
    let queries = model["additional_queries"].as_u64().unwrap();
    assert_eq!(model["observations"], 512 + queries);
    for key in ["trials", "trees", "graph", "representation"] {
        assert!(model.get(key).is_none(), "{key}");
    }

    let out = tmp.path().join("ranked");
    success(learn(
        &pkg,
        &[SAMPLED, &["--induce", "--ranking", "learned"]].concat(),
        &out,
    ));
    check_reading(&pkg, &out, "induced", "program");
    let ranked = report(&out, "tone::exact", "tone::preview");
    let ranked = &ranked["model"];
    assert_eq!(ranked["ranking"], "learned");
    let digest = ranked["cost_table_digest"].as_str().unwrap();
    assert!(digest.starts_with("sha256:"));
    assert_eq!(digest.len(), 71);
    assert_eq!(ranked["additional_queries"], queries);
    assert_eq!(ranked["program"], model["program"]);
    assert_eq!(ranked["search"], model["search"]);
    assert_eq!(ranked["search"]["work_limit"], 1 << 24);
    assert_eq!(ranked["search"]["rounds"], 1);
    assert_eq!(ranked["search"]["candidates"], 1);
    assert_eq!(ranked["search"]["peak_classes"], 1);
}

#[test]
fn memory_learns_a_copied_field_on_a_wide_record() {
    let tmp = Dir::new("learn-memory-record");
    let pkg = reading_fixture(&tmp);
    let out = tmp.path().join("memory");
    success(learn(&pkg, &[SAMPLED, &["--learn-memory"]].concat(), &out));
    check_reading(&pkg, &out, "learned", "memory");
    let info = report(&out, "tone::exact", "tone::preview");
    let model = &info["model"];
    let queries = model["additional_queries"].as_u64().unwrap();
    assert_eq!(model["observations"], 512 + queries);
    for key in ["program", "representation", "trials", "trees", "graph"] {
        assert!(model.get(key).is_none(), "{key}");
    }
}

#[test]
fn wide_record_search_respects_explicit_overrides() {
    let tmp = Dir::new("learn-record-overrides");
    let pkg = reading_fixture(&tmp);
    let out = tmp.path().join("out");
    for (extra, reason) in [
        (["--selection", "native"], "native"),
        (["--architecture", "tree"], "16 input"),
    ] {
        let run = learn(&pkg, &[SAMPLED, &extra].concat(), &out);
        assert_ne!(run.code, 0, "{}", run.summary());
        assert!(
            run.messages_of("K0603").iter().any(|m| m.contains(reason)),
            "{}",
            run.summary()
        );
        assert!(!out.exists());
    }
}

fn check_reading(pkg: &Path, out: &Path, architecture: &str, family: &str) {
    let info = report(out, "tone::exact", "tone::preview");
    assert_eq!(info["selection"], "static");
    assert_eq!(info["model"]["architecture"], architecture);
    assert_eq!(info["model"]["family"], family);
    assert_eq!(info["model"]["scalar_coordinates"], 31);
    assert_eq!(
        info["model"]["active_features"],
        serde_json::json!(["r.signal.level"])
    );
    let validation = &info["validation"];
    for (split, count) in [
        ("training", 512),
        ("random_holdout", 4096),
        ("boundary_holdout", 512),
    ] {
        assert_eq!(validation[split]["inputs"], count, "{split}");
        assert_eq!(validation[split]["exact"], count, "{split}");
    }
    assert_eq!(validation["inputs"], 5120);
    assert_eq!(validation["exact"], 5120);
    assert_eq!(validation["max_error"], 0);
    same_file(pkg, out, "src/tone.spec.mkt");
    let source = fs::read_to_string(out.join("src/tone.mkt")).unwrap();
    let (_, preview) = source.split_once("pub fn preview").unwrap();
    assert!(preview.contains("r.signal.level"), "{preview}");
    assert!(!preview.contains("exact("), "{preview}");
    success(kamotsu(out, &["test"]));
}

#[test]
fn counterexamples_catch_a_rare_pair_before_the_independent_panels() {
    check_rare_pair("learn-adaptive-pair", "u8");
}

#[test]
fn wide_counterexamples_report_only_the_checked_grid() {
    check_rare_pair("learn-wide-pair", "u64");
}

fn check_rare_pair(name: &str, word: &str) {
    let tmp = Dir::new(name);
    let pkg = fixture(&tmp);
    fs::write(
        pkg.join("src/tone.mkt"),
        "pub fn exact(x: u8, y: u8) -> u8 { if x == 137 && y == 91 { x +% y } else { x ^ y } }\n\n\
         pub fn preview(x: u8, y: u8) -> u8 { exact(x, y) }\n"
            .replace("u8", word),
    )
    .unwrap();
    fs::write(
        pkg.join("src/tone.spec.mkt"),
        r#"pub fn exact(x: u8, y: u8) -> u8
    ensures x == 0 && y == 0 ==> result == 0;

pub fn preview(x: u8, y: u8) -> u8
    ensures x == 0 && y == 0 ==> result == 0;

example exact(0, 0) admits 0;
example exact(0, 0) forbids 1;
example preview(0, 0) admits 0;
example preview(0, 0) forbids 1;
"#
        .replace("u8", word),
    )
    .unwrap();
    let out = tmp.path().join("fixed");
    let args = [
        "--item",
        "tone::exact",
        "--as",
        "tone::preview",
        "--max-error",
        "0",
        "--samples",
        "128",
        "--induce",
        "--ranking",
        "adaptive",
        "--counterexamples",
        "auto",
    ];
    success(learn(&pkg, &args, &out));
    let info = report(&out, "tone::exact", "tone::preview");
    let m = &info["model"];
    assert_eq!(m["ranking"], "adaptive");
    let checks = &m["counterexamples"];
    if word == "u8" {
        assert_eq!(checks["exhaustive"], true);
        assert_eq!(checks["checked"], 65536);
        assert_eq!(m["additional_queries"], 65408);
    } else {
        assert_eq!(checks["exhaustive"], false);
        let side = checks["grid_side"].as_u64().unwrap();
        assert!(side > 138);
        let calls = m["additional_queries"].as_u64().unwrap();
        assert!(calls <= 65536);
        assert_eq!(checks["checked"], 128 + calls);
        assert!(128 + calls >= side * side);
    }
    assert_eq!(checks["found"], 1);
    assert_eq!(checks["corrections"], 1);
    let search = &m["search"];
    assert_eq!(
        search["work"],
        search["size_work"].as_u64().unwrap() + search["learned_work"].as_u64().unwrap()
    );
    assert_eq!(info["validation"]["random_holdout"]["inputs"], 4096);
    same_file(&pkg, &out, "src/tone.spec.mkt");
    // Exercise the ordinary interpreter at the missed input independently.
    edit(
        &out.join("src/tone.spec.mkt"),
        "example preview(0, 0) admits 0;",
        "example preview(0, 0) admits 0;\nexample preview(137, 91) admits 228;",
    );
    success(kamotsu(&out, &["test"]));
}

fn hidden_xor_pair(tmp: &Dir) -> (PathBuf, u64, u64) {
    let pkg = fixture(tmp);
    let (x, y) = (0xfede_ba98_7654_3210u64, 0x8743_6211_abcd_4301u64);
    fs::write(
        pkg.join("src/tone.mkt"),
        format!(
            "pub fn exact(x: u64, y: u64) -> u64 {{
            if y == {y}u64 && x == {x}u64 {{ (x ^ y) ^ 1u64 }} else {{ x ^ y }}
        }}
        pub fn preview(x: u64, y: u64) -> u64 {{ exact(x, y) }}\n"
        ),
    )
    .unwrap();
    let mut spec = String::new();
    for name in ["exact", "preview"] {
        spec.push_str(&format!(
            "pub fn {name}(x: u64, y: u64) -> u64
            ensures x == 0 && y == 0 ==> result == 0;
        example {name}(0, 0) admits 0;
        example {name}(0, 0) forbids 1;\n"
        ));
    }
    fs::write(pkg.join("src/tone.spec.mkt"), &spec).unwrap();
    (pkg, x, y)
}

fn check_hidden_xor_pair(pkg: &Path, out: &Path, x: u64, y: u64) {
    same_file(pkg, out, "src/tone.spec.mkt");
    // These checks enter the example suite only after fitting.
    let path = out.join("src/tone.spec.mkt");
    let mut spec = fs::read_to_string(&path).unwrap();
    for (a, b, expected) in [
        (x, y, x ^ y ^ 1),
        (x - 1, y, (x - 1) ^ y),
        (x, y + 1, x ^ (y + 1)),
        (y, x, x ^ y),
    ] {
        spec.push_str(&format!("example preview({a}, {b}) admits {expected};\n"));
    }
    fs::write(path, spec).unwrap();
    success(kamotsu(out, &["test"]));
}

#[test]
fn guided_probes_find_a_full_width_exception_outside_the_validation_panels() {
    let tmp = Dir::new("learn-guided-u64");
    let (pkg, x, y) = hidden_xor_pair(&tmp);
    let out = tmp.path().join("fit");
    success(learn(
        &pkg,
        &[
            "--item",
            "tone::exact",
            "--as",
            "tone::preview",
            "--max-error",
            "0",
            "--samples",
            "128",
            "--induce",
            "--ranking",
            "adaptive",
            "--counterexamples",
            "guided",
        ],
        &out,
    ));
    let info = report(&out, "tone::exact", "tone::preview");
    let checks = &info["model"]["counterexamples"];
    assert_eq!(checks["mode"], "guided");
    assert_eq!(checks["exhaustive"], false);
    assert_eq!(checks["guidance_values"], 2);
    assert_eq!(checks["guided_found"], 1);
    assert_eq!(checks["corrections"], 1);
    assert!(checks["guided_queries"].as_u64().unwrap() >= 9);
    assert!(checks.get("grid_side").is_none());
    check_hidden_xor_pair(&pkg, &out, x, y);
}

#[test]
fn comparison_feedback_recovers_a_full_width_pair_without_values() {
    let tmp = Dir::new("learn-feedback-u64");
    let (pkg, x, y) = hidden_xor_pair(&tmp);
    let out = tmp.path().join("fit");
    let args = [
        SAMPLED,
        &[
            "--induce",
            "--ranking",
            "adaptive",
            "--counterexamples",
            "feedback",
            "--probe-limit",
            "131072",
        ],
    ]
    .concat();
    success(learn(&pkg, &args, &out));
    let info = report(&out, "tone::exact", "tone::preview");
    let model = &info["model"];
    let checks = &model["counterexamples"];
    assert_eq!(checks["mode"], "feedback");
    assert_eq!(checks["query_limit"], 131072);
    assert_eq!(checks["exhaustive"], false);
    assert_eq!(checks["feedback_found"], 1);
    assert_eq!(checks["found"], 1);
    assert_eq!(checks["corrections"], 1);
    let probes = checks["feedback_queries"].as_u64().unwrap();
    let calls = model["additional_queries"].as_u64().unwrap();
    assert!(0 < probes && probes <= calls && calls <= 131072);
    for key in [
        "probe_values",
        "probe_values_digest",
        "value_queries",
        "guidance_values",
        "guided_queries",
    ] {
        assert!(checks.get(key).is_none(), "{checks}");
    }
    check_hidden_xor_pair(&pkg, &out, x, y);
}

#[test]
fn comparison_feedback_recovers_three_disjoint_full_width_pairs() {
    check_three_disjoint_pairs("feedback");
}

#[test]
fn one_bit_feedback_recovers_three_disjoint_full_width_pairs() {
    check_three_disjoint_pairs("bit");
}

fn check_three_disjoint_pairs(mode: &str) {
    let tmp = Dir::new(&format!("learn-{mode}-three-pairs"));
    let (pkg, x, y) = hidden_xor_pair(&tmp);
    let (a, b) = (0x64ff_278e_848b_9327u64, 0xc1f4_0518_8b45_ed1du64);
    let (c, d) = (0xb39f_165a_0c79_2360u64, 0x3d09_aa95_654b_177fu64);
    edit(
        &pkg.join("src/tone.mkt"),
        "else { x ^ y }",
        &format!(
            "else if {a}u64 == x && y == {b}u64 {{ (x ^ y) ^ 2u64 }}
             else if y == {d}u64 && {c}u64 == x {{ (x ^ y) ^ 4u64 }}
             else {{ x ^ y }}"
        ),
    );
    let out = tmp.path().join("fit");
    let args = [
        SAMPLED,
        &[
            "--induce",
            "--ranking",
            "adaptive",
            "--counterexamples",
            mode,
        ],
    ]
    .concat();
    success(learn(&pkg, &args, &out));
    let info = report(&out, "tone::exact", "tone::preview");
    assert_eq!(info["proof"]["assumptions"], 0);
    let model = &info["model"];
    let checks = &model["counterexamples"];
    assert_eq!(checks["mode"], mode);
    assert_eq!(checks["exhaustive"], false);
    assert_eq!(checks["feedback_found"], 3);
    assert_eq!(checks["found"], 3);
    assert_eq!(checks["corrections"], 3);
    for key in [
        "probe_values",
        "probe_values_digest",
        "value_queries",
        "guidance_values",
        "guided_queries",
    ] {
        assert!(checks.get(key).is_none(), "{checks}");
    }
    let calls = model["additional_queries"].as_u64().unwrap();
    let probes = checks["feedback_queries"].as_u64().unwrap();
    assert!(3 <= probes && probes <= calls && calls <= 65536);
    if mode == "bit" {
        let bits = checks["feedback_bits"].as_u64().unwrap();
        assert!(probes <= bits && bits <= calls, "{checks}");
    } else {
        assert!(checks.get("feedback_bits").is_none());
    }
    same_file(&pkg, &out, "src/tone.spec.mkt");

    // Add the target pairs and cross-pair negatives only after publication.
    let path = out.join("src/tone.spec.mkt");
    let mut spec = fs::read_to_string(&path).unwrap();
    for (u, v, mask) in [(x, y, 1), (a, b, 2), (c, d, 4)] {
        for w in [y, b, d, v + 1] {
            let expected = if w == v { u ^ w ^ mask } else { u ^ w };
            spec.push_str(&format!("example preview({u}, {w}) admits {expected};\n"));
        }
    }
    fs::write(path, spec).unwrap();
    success(kamotsu(&out, &["test"]));
}

#[test]
fn one_bit_feedback_rejects_input_values_before_publication() {
    let tmp = Dir::new("learn-bit-values");
    let (pkg, x, y) = hidden_xor_pair(&tmp);
    let path = tmp.path().join("values.json");
    fs::write(&path, serde_json::to_vec(&[x, y]).unwrap()).unwrap();
    let out = tmp.path().join("fit");
    let args = [
        SAMPLED,
        &[
            "--induce",
            "--counterexamples",
            "bit",
            "--probe-values",
            path.to_str().unwrap(),
        ],
    ]
    .concat();
    let rejected = learn(&pkg, &args, &out);
    assert_ne!(rejected.code, 0);
    let message = format!("{}\n{}", rejected.summary(), rejected.stderr);
    assert!(
        message.contains("--probe-values") && message.contains("opaque"),
        "{message}"
    );
    assert!(!out.exists());
}

#[test]
fn opaque_probe_values_recover_a_full_width_xor_exception() {
    use sha2::{Digest, Sha256};

    let tmp = Dir::new("learn-opaque-values");
    let (pkg, x, y) = hidden_xor_pair(&tmp);
    let path = tmp.path().join("values.json");
    let out = tmp.path().join("fit");
    let args = [
        SAMPLED,
        &[
            "--induce",
            "--ranking",
            "adaptive",
            "--counterexamples",
            "opaque",
            "--probe-values",
            path.to_str().unwrap(),
        ],
    ]
    .concat();
    fs::write(&path, serde_json::to_vec(&[x, y, x]).unwrap()).unwrap();
    let rejected = learn(&pkg, &args, &out);
    assert_ne!(rejected.code, 0);
    let message = format!("{}\n{}", rejected.summary(), rejected.stderr);
    assert!(
        message.contains("--probe-values") && message.contains("distinct"),
        "{message}"
    );
    assert!(!out.exists());

    // The values are shuffled among distractors and have no field names or labels.
    let values = [u64::MAX, y, 31, 0x2345_6789_abcd_ef01, x, 97];
    fs::write(&path, serde_json::to_vec_pretty(&values).unwrap()).unwrap();
    success(learn(&pkg, &args, &out));
    let info = report(&out, "tone::exact", "tone::preview");
    let model = &info["model"];
    let checks = &model["counterexamples"];
    assert_eq!(checks["mode"], "opaque");
    assert_eq!(checks["exhaustive"], false);
    assert_eq!(checks["probe_values"], values.len());
    let bytes: Vec<_> = values.into_iter().flat_map(u64::to_le_bytes).collect();
    assert_eq!(
        checks["probe_values_digest"],
        format!("sha256:{:x}", Sha256::digest(bytes))
    );
    assert_eq!(checks["value_found"], 1);
    assert_eq!(checks["found"], 1);
    assert_eq!(checks["corrections"], 1);
    let probes = checks["value_queries"].as_u64().unwrap();
    let calls = model["additional_queries"].as_u64().unwrap();
    assert!(0 < probes && probes <= calls && calls <= 65536);
    for key in [
        "guidance_values",
        "guided_queries",
        "guided_found",
        "feedback_queries",
        "feedback_found",
    ] {
        assert!(checks.get(key).is_none(), "{checks}");
    }
    check_hidden_xor_pair(&pkg, &out, x, y);
}

#[test]
fn opaque_probes_learn_both_edges_of_a_hidden_u64_interval() {
    let tmp = Dir::new("learn-opaque-u64");
    let pkg = fixture(&tmp);
    // No training row lands in this interior 1/1024 of the word domain.
    let lo = 0x6666_6666_6666_6666u64;
    let hi = lo + (1 << 54) - 1;
    fs::write(
        pkg.join("src/tone.mkt"),
        format!(
            "pub fn exact(x: u64, y: u64) -> u64 {{
            if x >= {lo}u64 && x <= {hi}u64 {{ 1u64 }} else {{ 0u64 }}
        }}
        pub fn preview(x: u64, y: u64) -> u64 {{ exact(x, y) }}\n"
        ),
    )
    .unwrap();
    let mut spec = String::new();
    for name in ["exact", "preview"] {
        spec.push_str(&format!(
            "pub fn {name}(x: u64, y: u64) -> u64
            ensures x == 0 && y == 0 ==> result == 0;
        example {name}(0, 0) admits 0;
        example {name}(0, 0) forbids 1;\n"
        ));
    }
    fs::write(pkg.join("src/tone.spec.mkt"), &spec).unwrap();
    let out = tmp.path().join("fit");
    let args = [
        SAMPLED,
        &[
            "--induce",
            "--ranking",
            "adaptive",
            "--counterexamples",
            "opaque",
        ],
    ]
    .concat();
    success(learn(&pkg, &args, &out));
    let info = report(&out, "tone::exact", "tone::preview");
    assert_eq!(info["proof"]["assumptions"], 0);
    let model = &info["model"];
    assert_eq!(model["ranking"], "adaptive");
    let checks = &model["counterexamples"];
    assert_eq!(checks["mode"], "opaque");
    assert_eq!(checks["exhaustive"], false);
    assert_eq!(checks["range_guards"], 1);
    assert!(checks.get("guided_queries").is_none());
    assert!(checks.get("guidance_values").is_none());
    assert!(checks["opaque_found"].as_u64().unwrap() > 0);
    let probes = checks["opaque_queries"].as_u64().unwrap();
    let calls = model["additional_queries"].as_u64().unwrap();
    assert!(0 < probes && probes <= calls && calls <= 65536);
    same_file(&pkg, &out, "src/tone.spec.mkt");

    // Check the emitted program at both transitions only after fitting.
    for (x, expected) in [(lo - 1, 0), (lo, 1), (hi, 1), (hi + 1, 0)] {
        spec.push_str(&format!("example preview({x}, 37) admits {expected};\n"));
    }
    fs::write(out.join("src/tone.spec.mkt"), spec).unwrap();
    success(kamotsu(&out, &["test"]));
}

#[test]
fn exhaustive_cannot_silently_downgrade_on_a_wide_record() {
    let tmp = Dir::new("learn-exhaustive-wide");
    let pkg = reading_fixture(&tmp);
    let out = tmp.path().join("fit");
    let args = [SAMPLED, &["--induce", "--counterexamples", "exhaustive"]].concat();
    let run = learn(&pkg, &args, &out);
    assert_ne!(run.code, 0);
    assert!(
        run.messages_of("K0603")
            .iter()
            .any(|m| m.contains("16 input bits")),
        "{}",
        run.summary()
    );
    assert!(!out.exists());
}
