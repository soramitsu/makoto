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
