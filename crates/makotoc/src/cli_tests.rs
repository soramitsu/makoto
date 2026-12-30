use crate::cli_fixture::{streams, word, Scratch};
use serde_json::Value;
use std::fs;

#[test]
fn obligation_records_match_the_human_listing_in_goal_order() {
    let tmp = Scratch::new();
    word(&tmp.0);
    let (text, status) = streams(&tmp.0, &["obligations"], 0);
    let (json, _) = streams(&tmp.0, &["--message-format", "json", "obligations"], 0);
    let records: Vec<Value> = json.lines().filter(|line| line.starts_with('{'))
        .map(|line| serde_json::from_str(line).unwrap()).collect();
    let summary = records.last().unwrap();
    assert_eq!(summary["kind"], "status");
    assert_eq!(summary["component"], "Ukehi");
    assert!(status.contains(summary["message"].as_str().unwrap()));
    let mut expected = String::new();
    for row in records.iter().filter(|row| row["kind"] == "obligation") {
        use std::fmt::Write;
        writeln!(
            expected, "G{} {} {} {} {}",
            row["number"], row["id"].as_str().unwrap(), row["class"].as_str().unwrap(),
            row["span"].as_str().unwrap_or("<generated>"), row["goal"].as_str().unwrap(),
        ).unwrap();
    }
    assert!(!expected.is_empty());
    // The re-executed unit binary prints its harness banner first.
    assert!(text.ends_with(&expected), "{text}");
    assert!(!json.lines().any(|line| line.starts_with('G')));
}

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
        assert!(pair.get("rust_inline").is_none());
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
        &["emit-c", "--release", "--library-json", "--inline-rust"][..],
        &["emit-c", "--release", "--library-json", "--inline-rust", "--kernels"],
    ] {
        let output = invoke(args);
        let line = output.lines().find(|s| s.starts_with('{')).unwrap();
        let pair: Value = serde_json::from_str(line).unwrap();
        assert!(header.ends_with(pair["header"].as_str().unwrap()));
        let definitions = pair["rust_inline"].as_object().unwrap();
        assert_eq!(definitions.len(), 1);
        let (symbol, definition) = definitions.iter().next().unwrap();
        assert!(symbol.ends_with("_4word_value"));
        assert!(definition.as_str().unwrap().contains(&format!("pub fn {symbol}() -> u8")));
        assert_eq!(pair.get("sha256_kernels").is_some(), args.contains(&"--kernels"));
    }
    for args in [
        &["emit-c", "--library-json", "--inline-rust"][..],
        &["emit-c", "--release", "--inline-rust"],
    ] {
        assert!(streams(&tmp.0, args, 2).1.contains("--inline-rust"));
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
        &["emit-c", "--release", "--library-json", "--inline-rust"],
        &["emit-c", "--release", "--tune", "metal", "--library-json", "--kernels"],
    ] {
        let (stdout, stderr) = streams(&tmp.0, args, 1);
        assert!(!stdout.lines().any(|line| line.starts_with('{')));
        assert!(stderr.contains("word::value"));
    }
}

#[test]
fn metal_checks_proofs_and_reports_the_launch_abi() {
    let tmp = Scratch::new();
    word(&tmp.0);
    let args = ["emit-metal", "--release", "--item", "word::value"];
    let invoke = |extra: &[&str]| {
        let command = [args.as_slice(), &["--library-json"], extra].concat();
        let output = streams(&tmp.0, &command, 0).0;
        serde_json::from_str::<Value>(output.lines().find(|s| s.starts_with('{')).unwrap()).unwrap()
    };
    let map = invoke(&["--items-per-thread", "4"]);
    assert_eq!(map["format"], "makoto-metal-1");
    assert_eq!(map["entry"], "mk_map");
    assert_eq!(map["input_words"], 1);
    assert_eq!(map["items_per_thread"], 4);
    assert!(map["source"].as_str().unwrap().contains("if (i >= count) break;"));
    let function = invoke(&["--device-function"]);
    assert_eq!(function["entry"], "mk_entry");
    assert!(function["input_words"].is_null());
    assert!(!function["source"].as_str().unwrap().contains("kernel void"));
    for opts in [
        &["--items-per-thread", "3"][..],
        &["--device-function", "--items-per-thread", "2"][..],
        &["--item", "word::value"][..],
    ] {
        streams(&tmp.0, &[args.as_slice(), opts].concat(), 2);
    }
    streams(&tmp.0, &["emit-metal", "--release"], 2);
    streams(&tmp.0, &["emit-metal", "--item", "word::value"], 2);
    let missing = streams(&tmp.0, &["emit-metal", "--release", "--item", "word::missing"], 1);
    assert!(missing.1.contains("K0104"));
    fs::write(tmp.0.join("src/word.mkt"), "pub fn value() -> u8 { 11 }\n").unwrap();
    let rejected = streams(&tmp.0, &args, 1);
    assert!(!rejected.0.contains("mk_map"));
}

#[test]
fn metal_pgo_selects_verified_source_and_rejects_inconsistent_measurements() {
    use serde_json::json;
    let tmp = Scratch::new();
    word(&tmp.0);
    let args = [
        "emit-metal",
        "--release",
        "--item",
        "word::value",
        "--library-json",
    ];
    let run = |extra: &[&str], code| streams(&tmp.0, &[args.as_slice(), extra].concat(), code);
    let parse = |s: String| {
        serde_json::from_str::<Value>(s.lines().find(|s| s.starts_with('{')).unwrap()).unwrap()
    };
    let bundle = parse(run(&["--profile-generate"], 0).0);
    run(&["--schedule-arithmetic"], 2);
    run(&["--mixed-rotations"], 2);
    run(&["--profile-generate", "--mixed-rotations", "--schedule-arithmetic"], 2);
    let mixed = parse(run(&["--profile-generate", "--mixed-rotations"], 0).0);
    assert_eq!(mixed, bundle);
    // No independent loops or calls in this item. Keep one copy of each map.
    let scheduled = parse(run(&["--profile-generate", "--schedule-arithmetic"], 0).0);
    assert_eq!(scheduled, bundle);
    let variants = &bundle["variants"];
    assert_eq!(variants.as_array().unwrap().len(), 3);
    assert_eq!(variants[0]["source"], parse(run(&[], 0).0)["source"]);
    let checks = json!(["a".repeat(64), "b".repeat(64), "c".repeat(64)]);
    let row = |i: usize, ns: [u64; 3]| {
        json!({
            "id": variants[i]["id"], "width": 128, "checks": checks,
            "ns": ns, "library": "e".repeat(64), "air": {"instructions": 10},
            "source": "UNTRUSTED"
        })
    };
    let data = json!({
        "format": "makoto-metal-pgo-1", "core": bundle["core"], "set": bundle["set"],
        "item": "word::value", "device_function": false, "device": {"registry_id":"123"},
        "workload": "f".repeat(64), "checks": checks,
        "records": [row(0,[70,50,60]), row(1,[40,30,9999]), row(2,[41,42,43])]
    });
    let apply = |data: &Value, code| {
        fs::write(tmp.0.join("feedback.json"), data.to_string()).unwrap();
        run(&["--profile-use", "feedback.json"], code)
    };
    let winner = parse(apply(&data, 0).0);
    assert_eq!(winner["source"], variants[1]["source"]);
    assert_eq!(winner["profile"]["record"], 1);
    assert_eq!(winner["profile"]["width"], 128);
    assert_eq!(winner["profile"]["median_ns"], 40.0);
    let mut tie = data.clone();
    tie["records"][0]["ns"] = json!([39, 40, 41]);
    assert_eq!(parse(apply(&tie, 0).0)["profile"]["record"], 0);
    for (key, bad) in [
        ("/set", json!("stale")),
        ("/core", json!("stale")),
        ("/device_function", json!(true)),
        ("/records/0/id", variants[2]["id"].clone()),
        ("/records/1/id", json!("unknown")),
        ("/records/0/width", json!(0)),
        ("/records/0/checks/0", json!("d".repeat(64))),
        ("/records/1/ns", json!([10, 20])),
        ("/records/1/ns/0", json!(-1)),
        ("/records", json!([row(2, [1, 2, 3])])),
    ] {
        let mut invalid = data.clone();
        *invalid.pointer_mut(key).unwrap() = bad;
        let (out, err) = apply(&invalid, 1);
        assert!(!out.contains("mk_map") && err.contains("K0104"), "{key}");
    }
    run(&["--profile-generate", "--unroll"], 2);
    run(&["--profile-generate", "--profile-use", "feedback.json"], 2);
    run(
        &["--profile-use", "feedback.json", "--items-per-thread", "2"],
        2,
    );
    fs::write(tmp.0.join("src/word.mkt"), "pub fn value() -> u8 { 11 }\n").unwrap();
    let (out, err) = apply(&data, 1);
    assert!(!out.contains("mk_map") && err.contains("word::value"));
}
