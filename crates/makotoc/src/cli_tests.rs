use crate::cli_fixture::{streams, word, Scratch};
use serde_json::Value;
use std::fs;

#[test]
fn paired_c_output_agrees_with_the_separate_header_and_source() {
    let tmp = Scratch::new();
    word(&tmp.0);
    let invoke = |args: &[&str]| streams(&tmp.0, args, 0).0;
    let header = invoke(&["emit-c", "--header"]);
    let checked = invoke(&["emit-c", "--library"]);
    let release = invoke(&["emit-c", "--release", "--library"]);
    for (args, source) in [
        (&["emit-c", "--library-json"][..], checked),
        (&["emit-c", "--release", "--library-json"][..], release),
    ] {
        let output = invoke(args);
        let line = output.lines().find(|s| s.starts_with('{')).unwrap();
        let pair: Value = serde_json::from_str(line).unwrap();
        for (key, separate) in [("header", &header), ("source", &source)] {
            let text = pair[key].as_str().unwrap();
            assert!(!text.is_empty());
            assert!(separate.ends_with(text), "different {key} for {args:?}");
        }
    }
    for target in ["portable", "arm64", "metal"] {
        let output = invoke(&["emit-c", "--release", "--library-json", "--kernels", "--tune", target]);
        let line = output.lines().find(|s| s.starts_with('{')).unwrap();
        let pair: Value = serde_json::from_str(line).unwrap();
        assert!(header.ends_with(pair["header"].as_str().unwrap()));
        for key in ["arm64", "metal"] {
            assert_eq!(pair["sha256_kernels"].get(key), Some(&Value::Null));
        }
    }
    for args in [
        &["emit-c", "--library-json", "--kernels"][..],
        &["emit-c", "--release", "--kernels"],
    ] {
        assert!(streams(&tmp.0, args, 2).1.contains("--kernels"));
    }
    for args in [
        &["emit-c", "--tune", "arm64"][..],
        &["emit-c", "--release", "--tune", "unknown"],
        &["emit-c", "--release", "--tune", "metal", "--tune", "arm64"],
    ] {
        assert!(streams(&tmp.0, args, 2).1.contains("--tune"));
    }
    for flag in ["--library", "--header"] {
        let (_, error) = streams(&tmp.0, &["emit-c", "--library-json", flag], 2);
        assert!(error.contains("--library-json selects both"));
    }
}

#[test]
fn a_false_postcondition_remains_inspectable_but_blocks_both_emission_modes() {
    let tmp = Scratch::new();
    word(&tmp.0);
    let (core, _) = streams(&tmp.0, &["emit-core"], 0);
    let line = core.lines().find(|s| s.starts_with('{')).unwrap();
    let parsed: Value = serde_json::from_str(line).unwrap();
    assert!(parsed.is_object());
    assert!(streams(&tmp.0, &["emit-core", "--pretty"], 0)
        .0
        .contains("value"));
    fs::write(tmp.0.join("src/word.mkt"), "pub fn value() -> u8 { 11 }\n").unwrap();
    let (goals, _) = streams(&tmp.0, &["--message-format", "json", "obligations"], 0);
    let goal = goals
        .lines()
        .filter(|s| s.starts_with('{'))
        .map(|s| serde_json::from_str::<Value>(s).unwrap())
        .find(|v| v["kind"] == "obligation" && v["class"] == "postcondition")
        .unwrap();
    assert_eq!(goal["id"], "word::value#s0.postcondition.1");
    for args in [
        &["emit-core"][..],
        &["emit-c", "--library-json"],
        &["emit-c", "--release", "--tune", "metal", "--library-json", "--kernels"],
    ] {
        let (stdout, stderr) = streams(&tmp.0, args, 1);
        assert!(!stdout.lines().any(|line| line.starts_with('{')));
        assert!(stderr.contains("word::value"));
    }
}
