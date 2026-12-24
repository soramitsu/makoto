//! Exercise the checked search and its emitted seed beyond the small fitter.
use super::{copy_package, kamotsu, learn, repo, report, success, Dir};
use num_bigint::BigInt;
use serde_json::json;
use std::fs;

fn pow2(bits: usize) -> BigInt {
    BigInt::from(1) << bits
}

fn exact_cases(example: &str, item: &str, base: BigInt, selection: &str) {
    let tmp = Dir::new("warm-wide");
    let pkg = tmp.path();
    copy_package(&repo().join("examples").join(example), pkg);
    let out = pkg.join("learned");
    // Adjacent targets have the same float representation. The input
    // varies independently and always takes more than 100 cold updates.
    let cases: Vec<_> = (0u32..15)
        .map(|i| {
            [
                (&base + 1500u32 + i * i).to_string(),
                (&base + i).to_string(),
            ]
        })
        .collect();
    fs::write(pkg.join("calls.json"), serde_json::to_vec(&cases).unwrap()).unwrap();
    success(learn(
        pkg,
        &[
            "--item",
            item,
            "--warm-start",
            "--inputs",
            "calls.json",
            "--probes",
            "10",
            "--architecture",
            "affine",
            "--max-error",
            "0",
            "--selection",
            selection,
        ],
        &out,
    ));
    let info = report(&out, item, &format!("{item}_learned"));
    assert_eq!(info["proof"]["assumptions"], 0);
    assert_eq!(info["model"]["target"], "target");
    assert_eq!(info["model"]["seed"]["family"], "affine");
    let v = &info["validation"];
    assert_eq!(v["probes"]["pool_size"], 15);
    assert_eq!(v["inputs"], 10);
    assert_eq!(v["seed"]["inputs"], 8);
    assert_eq!(v["seed"]["exact"], 8);
    assert_eq!(v["seed"]["max_error"], "0");
    let rows = v["selection_rows"].as_array().unwrap();
    assert_eq!(rows.len(), 2);
    for row in rows {
        assert!(cases.iter().any(|x| row["input"] == json!(x)));
        assert_eq!(row["teacher"], row["input"][1]);
        assert_eq!(row["result"], row["teacher"]);
        assert!(row["candidate_steps"].as_u64().unwrap() < row["teacher_steps"].as_u64().unwrap());
        if selection == "native" {
            assert!(row["native"]["candidate_ns"].as_f64().unwrap() > 0.0);
        }
    }
    success(kamotsu(&out, &["test"]));
}

#[test]
fn exact_machine_and_signed_searches_preserve_all_digits() {
    for (name, base) in [
        ("trim64", pow2(64) - 4096u32),
        ("trim128", pow2(128) - 4096u32),
        ("trim_signed", -pow2(350)),
    ] {
        exact_cases(
            "learn-warm-start-wide",
            &format!("wide::{name}"),
            base,
            "static",
        );
    }
}

#[cfg(any(target_os = "macos", target_os = "linux"))]
#[test]
fn native_warm_start_at_four_hundred_bits() {
    exact_cases(
        "learn-warm-start-wide",
        "wide::trim_unsigned",
        pow2(400),
        "native",
    );
}

#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "replays the entire std::uint library per proposal, run with --release"
)]
fn uint_is_one_unsigned_coordinate_per_parameter() {
    exact_cases(
        "learn-warm-start-u256",
        "x::y",
        pow2(256) - 4096u32,
        "static",
    );
}

#[test]
fn generated_wide_rows_are_split_before_fitting() {
    let tmp = Dir::new("warm-generated");
    let pkg = tmp.path();
    copy_package(&repo().join("examples/learn-warm-start-wide"), pkg);
    let out = pkg.join("learned");
    success(learn(
        pkg,
        &[
            "--warm-start",
            "--item",
            "wide::trim_signed",
            "--samples",
            "32",
            "--selection",
            "static",
            "--max-error",
            "0",
        ],
        &out,
    ));
    let info = report(&out, "wide::trim_signed", "wide::trim_signed_learned");
    let v = &info["validation"];
    assert_eq!(v["sampling"], "generated");
    assert_eq!(v["seed"]["exact"], 25);
    assert_eq!(v["selection_rows"].as_array().unwrap().len(), 7);
    assert!(v["candidate_steps"].as_u64().unwrap() < v["teacher_steps"].as_u64().unwrap());
}

#[test]
fn learns_a_fractional_slope_above_machine_precision() {
    let tmp = Dir::new("warm-fraction");
    let pkg = tmp.path();
    copy_package(&repo().join("examples/learn-warm-start-wide"), pkg);
    fs::write(
        pkg.join("src/wide.mkt"),
        r#"
pub fn half(input: BigUint, target: BigUint) -> BigUint {
    let mut candidate = input;
    while candidate * 2 > target
        decreases candidate
    {
        candidate = candidate - 1;
    }
    candidate
}
"#,
    )
    .unwrap();
    fs::write(
        pkg.join("src/wide.spec.mkt"),
        r#"
pub fn half(input: BigUint, target: BigUint) -> BigUint
    ensures result * 2 <= target;
example half(12, 10) admits 5;
example half(12, 10) forbids 6;
"#,
    )
    .unwrap();
    let rows: Vec<_> = (0u32..15)
        .map(|i| {
            let n = pow2(380) + i;
            [(&n + 128u32 + i * i).to_string(), (&n * 2u8).to_string()]
        })
        .collect();
    fs::write(pkg.join("calls.json"), serde_json::to_vec(&rows).unwrap()).unwrap();
    let out = pkg.join("trained");
    success(learn(
        pkg,
        &[
            "--item",
            "wide::half",
            "--warm-start",
            "--architecture",
            "affine",
            "--max-error",
            "0",
            "--inputs",
            "calls.json",
            "--selection",
            "static",
        ],
        &out,
    ));
    let info = report(&out, "wide::half", "wide::half_learned");
    assert_eq!(info["model"]["seed"]["model"]["divisor"], "2");
    for row in info["validation"]["selection_rows"].as_array().unwrap() {
        let target = row["input"][1].as_str().unwrap().parse::<BigInt>().unwrap();
        assert_eq!(row["result"], (target / 2u8).to_string());
    }
}

#[test]
fn rejects_out_of_range_arguments_and_excess_seed_error() {
    let tmp = Dir::new("warm-errors");
    let pkg = tmp.path();
    copy_package(&repo().join("examples/learn-warm-start-wide"), pkg);
    let out = pkg.join("unused");
    for (item, bad, expected) in [
        ("wide::trim64", pow2(64), "u64"),
        ("wide::trim128", pow2(128), "u128"),
        ("wide::trim_unsigned", -pow2(500), "BigUint"),
    ] {
        fs::write(pkg.join("bad.json"), format!(r#"[[0,0],[1,"{bad}"]]"#)).unwrap();
        let run = learn(
            pkg,
            &["--warm-start", "--item", item, "--inputs", "bad.json"],
            &out,
        );
        assert_eq!(run.code, 1, "{}", run.summary());
        assert!(
            run.summary()
                .contains(&format!("outside the range of {expected}")),
            "{}",
            run.summary()
        );
        assert!(!out.exists());
    }
    let rows: Vec<_> = (0u32..10)
        .map(|i| {
            let target = pow2(300) * i;
            [(&target + 300u32).to_string(), target.to_string()]
        })
        .collect();
    fs::write(pkg.join("hard.json"), serde_json::to_vec(&rows).unwrap()).unwrap();
    let run = learn(
        pkg,
        &[
            "--max-error",
            &pow2(280).to_string(),
            "--item",
            "wide::trim_unsigned",
            "--warm-start",
            "--architecture",
            "constant",
            "--inputs",
            "hard.json",
        ],
        &out,
    );
    assert_eq!(run.code, 1, "{}", run.summary());
    assert!(
        run.summary().contains("training error budget"),
        "{}",
        run.summary()
    );
    assert!(!out.exists());
}

#[test]
fn legacy_u64_can_learn_a_residual_from_a_smaller_threshold() {
    let tmp = Dir::new("warm-legacy");
    let pkg = tmp.path();
    copy_package(&repo().join("examples/learn-warm-start"), pkg);
    fs::write(
        pkg.join("src/x.mkt"),
        r#"
pub fn y(input: u64, target: u32) -> u64 {
    let mut candidate = 0u64;
    while input - candidate > (target as u64)
        invariant candidate <= input
        decreases input - candidate
    {
        if input - candidate - (target as u64) > 64 {
            candidate = input - (target as u64) - 64;
        } else {
            candidate = candidate + 1;
        }
    }
    candidate
}
"#,
    )
    .unwrap();
    fs::write(
        pkg.join("src/x.spec.mkt"),
        r#"
pub fn y(input: u64, target: u32) -> u64
    ensures result <= input
    ensures input - result <= target;
example y(500, 7) admits 493;
example y(500, 7) forbids 0;
"#,
    )
    .unwrap();
    let out = pkg.join("legacy");
    success(learn(
        pkg,
        &[
            "--item",
            "x::y",
            "--warm-start",
            "--architecture",
            "affine",
            "--samples",
            "64",
            "--selection",
            "static",
            "--max-error",
            "0",
        ],
        &out,
    ));
    let info = report(&out, "x::y", "x::y_learned");
    assert_eq!(info["validation"]["seed"]["max_error"], "0");
    assert!(!fs::read_to_string(out.join("src/x.mkt"))
        .unwrap()
        .contains("BigInt"));
    for row in info["validation"]["selection_rows"].as_array().unwrap() {
        let n = |i: usize| row["input"][i].as_str().unwrap().parse::<u64>().unwrap();
        assert_eq!(row["result"], n(0).saturating_sub(n(1)).to_string());
    }
}
