//! Compiler component commands with the Lean installation hidden.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn transfer() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/transfer").canonicalize().unwrap()
}

fn makotoc(args: &[&str]) -> (i32, Vec<u8>, String) {
    let missing = Path::new(env!("CARGO_TARGET_TMPDIR")).join("makotoc-absent-elan");
    assert!(!missing.exists());
    let out = Command::new(env!("CARGO_BIN_EXE_makotoc"))
        .env("ELAN_HOME", missing)
        .env("KAMOTSU_EVIDENCE_CACHE", "off")
        .args(args)
        .output()
        .unwrap();
    (out.status.code().unwrap_or(-1), out.stdout, String::from_utf8_lossy(&out.stderr).into_owned())
}

#[test]
fn an_unproved_postcondition_blocks_compiler_output_and_execution() {
    let package = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("makotoc-false-contract-{}", std::process::id()));
    fs::create_dir_all(package.join("src")).unwrap();
    fs::copy(transfer().join("Kamotsu.toml"), package.join("Kamotsu.toml")).unwrap();
    fs::write(
        package.join("src/main.mkt"),
        "fn wrong() -> u8 ensures result == 7 { 8 }\n\n\
         fn main() uses io { print_str(\"started\"); }\n",
    )
    .unwrap();
    let path = package.to_str().unwrap();
    for args in [
        vec!["check", path],
        vec!["emit-core", path],
        vec!["emit-core", "--pretty", path],
        vec!["emit-c", path],
        vec!["emit-c", "--release", path],
        vec!["run", path],
    ] {
        let (code, output, err) = makotoc(&args);
        assert_eq!(code, 1, "{args:?}: {err}");
        assert!(output.is_empty(), "{args:?}: {output:?}");
        assert!(err.contains("K0208"), "{args:?}: {err}");
        assert!(
            err.contains("K0201") && err.contains("main::wrong") && err.contains("postcondition"),
            "{args:?}: {err}"
        );
    }
    let scripts = package.join("proofs/main");
    fs::create_dir_all(&scripts).unwrap();
    fs::write(scripts.join("wrong.proof"), format!("-- @goal main::wrong#s999.postcondition.1 sha256:{}\nukehi_auto\n", "0".repeat(64))).unwrap();
    let (code, output, err) = makotoc(&["obligations", path]);
    assert_eq!(code, 0, "{err}");
    assert!(String::from_utf8(output).unwrap().contains("main::wrong"));
    assert!(!package.join("Kamotsu.lock").exists());
    fs::remove_dir_all(package).unwrap();
}

#[test]
fn check_emit_obligations_and_run() {
    let pkg = transfer();
    let p = pkg.to_str().unwrap();
    let (code, _, err) = makotoc(&["check", p]);
    assert_eq!(code, 0, "{err}");

    let (code, core, err) = makotoc(&["emit-core", p]);
    assert_eq!(code, 0, "{err}");
    let text = String::from_utf8(core).unwrap();
    let v = makoto_base::from_canonical(text.trim_end_matches('\n')).expect("canonical Core JSON");
    assert_eq!(v["package"], "transfer");
    let (code, again, _) = makotoc(&["emit-core", p]);
    assert_eq!(code, 0);
    assert_eq!(again, text.as_bytes(), "Core is deterministic");
    let (code, pretty, _) = makotoc(&["emit-core", "--pretty", p]);
    assert_eq!(code, 0);
    assert!(String::from_utf8_lossy(&pretty).contains("transfer"));

    let (code, checked, err) = makotoc(&["emit-c", p]);
    assert_eq!(code, 0, "{err}");
    let (code, release, _) = makotoc(&["emit-c", "--release", p]);
    assert_eq!(code, 0);
    assert_ne!(checked, release, "release C erases the runtime checks");
    assert!(err.contains("generated"), "{err}");

    let (code, list, err) = makotoc(&["obligations", p]);
    assert_eq!(code, 0, "{err}");
    let list = String::from_utf8(list).unwrap();
    assert!(list.lines().count() >= 20);
    assert!(list.lines().next().unwrap().starts_with("G1 "));
    assert!(list.contains("bank::transfer#") && list.contains(" postcondition "));
    let (code, json, _) = makotoc(&["--message-format", "json", "obligations", p]);
    assert_eq!(code, 0);
    let records = String::from_utf8(json).unwrap().lines().filter(|l| l.contains("\"kind\":\"obligation\"")).count();
    assert_eq!(records, list.lines().count());

    let (code, out, err) = makotoc(&["run", p]);
    assert_eq!(code, 0, "{err}");
    assert_eq!(out, b"true 70 50\nfalse 70 50\nfalse 70 18446744073709551614\n");
}

#[test]
fn parallel_shift_map_requires_a_proved_shift_bound() {
    let package = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("makotoc-parallel-shift-{}", std::process::id()));
    fs::create_dir_all(package.join("src")).unwrap();
    fs::copy(transfer().join("Kamotsu.toml"), package.join("Kamotsu.toml")).unwrap();
    let file = package.join("src/main.mkt");
    let source = include_str!("../../../examples/norito/benchmark/map.mkt")
        .replace("seed: u64)", "seed: u64, shift: u32)\n    requires shift < 64")
        .replace(">> 30", ">> shift");
    fs::write(&file, &source).unwrap();
    let path = package.to_str().unwrap();
    let dispatch = "dispatch_apply_f(chunks,";
    let (code, checked, err) = makotoc(&["emit-c", path]);
    assert_eq!(code, 0, "{err}");
    assert!(!String::from_utf8_lossy(&checked).contains(dispatch));
    let (code, release, err) = makotoc(&["emit-c", "--release", path]);
    assert_eq!(code, 0, "{err}");
    assert!(String::from_utf8_lossy(&release).contains(dispatch));
    // This loop reads the first output after earlier iterations may have changed it.
    fs::write(&file, source.replace("input[i] ^ seed", "input[i] ^ out[0] ^ seed")).unwrap();
    let (code, sequential, err) = makotoc(&["emit-c", "--release", path]);
    assert_eq!(code, 0, "{err}");
    assert!(!String::from_utf8_lossy(&sequential).contains(dispatch));

    fs::write(&file, source.replace("requires shift < 64", "")).unwrap();
    let (code, output, err) = makotoc(&["emit-c", "--release", path]);
    assert_eq!(code, 1, "{err}");
    assert!(output.is_empty());
    assert!(err.contains("K0201") && err.contains(".shift."), "{err}");
    fs::remove_dir_all(package).unwrap();
}

#[test]
fn a_parallel_map_must_establish_the_result_for_every_output_element() {
    let package = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("makotoc-parallel-result-{}", std::process::id()));
    let example = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/parallel-map");
    fs::create_dir_all(package.join("src")).unwrap();
    for file in ["Kamotsu.toml", "src/main.mkt", "src/map.mkt", "src/map.spec.mkt"] {
        fs::copy(example.join(file), package.join(file)).unwrap();
    }
    let path = package.to_str().unwrap();
    let (code, output, err) = makotoc(&["emit-c", "--release", path]);
    assert_eq!(code, 0, "{err}");
    assert!(String::from_utf8_lossy(&output).contains("dispatch_apply_f(chunks,"));
    fs::write(package.join("map.c"), output).unwrap();
    let built = Command::new("cc").current_dir(&package)
        .args(["-std=c11", "-O2", "map.c", "-o", "map"]).output().unwrap();
    assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
    assert!(Command::new(package.join("map")).status().unwrap().success());
    // Every addition still fits, but the implementation now gives the wrong answer.
    let file = package.join("src/map.mkt");
    let source = fs::read_to_string(&file).unwrap();
    fs::write(&file, source.replace("out[i] = c + 1 + 1 + 1 + 1", "out[i] = c + 1 + 1 + 1")).unwrap();
    let (code, output, err) = makotoc(&["emit-c", "--release", path]);
    assert_eq!(code, 1, "{err}");
    assert!(output.is_empty() && err.contains("invariant_preserved"), "{err}");
    fs::remove_dir_all(package).unwrap();
}

#[test]
fn requested_assurance_level_kernel_and_capability_ceiling_gate_compiler_output() {
    let package = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("makotoc-profile-{}", std::process::id()));
    fs::create_dir_all(package.join("src")).unwrap();
    fs::copy(transfer().join("Kamotsu.toml"), package.join("Kamotsu.toml")).unwrap();
    fs::write(package.join("src/main.mkt"), "fn main() uses io { println(); }").unwrap();
    let kernel = format!("[policy]\nkernels = [\"sha256:{}\"]", "00".repeat(32));
    for (policy, diagnostic) in [
        ("[policy]\nminimum_stage = \"S1\"", "O0910"),
        (kernel.as_str(), "O0911"),
        ("[capabilities]\nallow = []", "O0916"),
    ] {
        fs::write(package.join("Kotowari.toml"), policy).unwrap();
        let path = package.to_str().unwrap();
        for args in [vec!["emit-c", "--release", path], vec!["run", path]] {
            let (status, output, err) = makotoc(&args);
            assert_eq!(status, 1, "{args:?}: {err}");
            assert!(err.contains(diagnostic) && output.is_empty(), "{args:?}: {err}");
        }
    }
    fs::remove_dir_all(package).unwrap();
}

#[test]
fn usage_errors() {
    assert_eq!(makotoc(&[]).0, 2);
    assert_eq!(makotoc(&["frobnicate"]).0, 2);
    assert_eq!(makotoc(&["emit-c", "--pretty"]).0, 2);
    let (code, _, err) = makotoc(&["check", "/nonexistent/package"]);
    assert_eq!(code, 1, "{err}");
}
