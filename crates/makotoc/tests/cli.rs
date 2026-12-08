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
fn omitted_nonlinear_premise_cannot_prove_an_unrelated_lower_bound() {
    let package = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("makotoc-product-premise-{}", std::process::id()));
    fs::create_dir_all(package.join("src")).unwrap();
    fs::write(
        package.join("Kamotsu.toml"),
        "[package]\nname = \"product\"\nversion = \"0.1.0\"\nedition = \"2027\"\n\
         \n[toolchain]\nmakoto = \"0.1.0\"\n",
    )
    .unwrap();
    let source = "fn check_bound(x: i32, y: i32, z: i32)
    requires (x as int) * (y as int) >= (z as int)
    requires x >= 0
{ assert (x as int) + 1 >= 1; }
fn main() {}
";
    let path = package.to_str().unwrap();
    let main = package.join("src/main.mkt");
    fs::write(&main, source).unwrap();
    let (status, c, diagnostics) = makotoc(&["emit-c", path]);
    assert_eq!(status, 0, "{diagnostics}");
    assert!(!c.is_empty());

    // With x = -1 and y = z = 0 the product premise holds and the assertion fails.
    fs::write(main, source.replace("    requires x >= 0\n", "")).unwrap();
    for command in ["check", "emit-core", "emit-c", "run"] {
        let (status, output, diagnostics) = makotoc(&[command, path]);
        assert_eq!(status, 1, "{command}: {diagnostics}");
        assert!(output.is_empty(), "{command}: {output:?}");
        assert!(
            diagnostics.contains("open obligation `main::check_bound#s0.assert.1`"),
            "{diagnostics}"
        );
    }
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
    assert!(String::from_utf8_lossy(&checked).contains(dispatch));
    let (code, release, err) = makotoc(&["emit-c", "--release", path]);
    assert_eq!(code, 0, "{err}");
    assert!(String::from_utf8_lossy(&release).contains(dispatch));
    // This loop reads the first output after earlier iterations may have changed it.
    fs::write(&file, source.replace("input[i] ^ seed", "input[i] ^ out[0] ^ seed")).unwrap();
    for args in [vec!["emit-c", path], vec!["emit-c", "--release", path]] {
        let (code, sequential, err) = makotoc(&args);
        assert_eq!(code, 0, "{err}");
        assert!(!String::from_utf8_lossy(&sequential).contains(dispatch));
    }

    fs::write(&file, source.replace("requires shift < 64", "")).unwrap();
    for args in [vec!["emit-c", path], vec!["emit-c", "--release", path]] {
        let (code, output, err) = makotoc(&args);
        assert_eq!(code, 1, "{err}");
        assert!(output.is_empty());
        assert!(err.contains("K0201") && err.contains(".shift."), "{err}");
    }
    fs::remove_dir_all(package).unwrap();
}

#[test]
fn signed_shift_map_uses_the_proved_source_result() {
    let package = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("makotoc-signed-shift-{}", std::process::id()));
    fs::create_dir_all(package.join("src")).unwrap();
    fs::copy(transfer().join("Kamotsu.toml"), package.join("Kamotsu.toml")).unwrap();
    let file = package.join("src/main.mkt");
    let source = r#"fn transform(out: &mut [i32], input: &[i32], bits: u32)
    requires input.len() == out.len() && bits < 32
    ensures forall |k in 0..out.len()| out[k] == input[k] >> bits
{
    let mut i: usize = 0;
    while i < input.len()
        invariant i <= input.len() && input.len() == out.len()
        invariant forall |k in 0..i| out[k] == input[k] >> bits
        decreases input.len() - i
    {
        out[i] = input[i] >> bits;
        i += 1;
    }
}
fn main() {}
"#;
    fs::write(&file, source).unwrap();
    let path = package.to_str().unwrap();
    let (code, release, err) = makotoc(&["emit-c", "--release", path]);
    assert_eq!(code, 0, "{err}");
    let c = String::from_utf8(release).unwrap();
    assert!(c.contains("&& mk_bulk_map32_") && c.contains("mk_i_shr(x0_0,"));
    let false_result = source.replacen("out[k] == input[k] >> bits", "out[k] == input[k]", 1);
    fs::write(&file, false_result).unwrap();
    let (code, output, _) = makotoc(&["emit-c", "--release", path]);
    assert_ne!(code, 0);
    assert!(output.is_empty());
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
    assert_eq!(makotoc(&["emit-c", "--header", "--library-json"]).0, 2);
    let (code, _, err) = makotoc(&["check", "/nonexistent/package"]);
    assert_eq!(code, 1, "{err}");
}

// A separate C translation unit consumes both headers, links the two independent
// implementations, and exercises the target ABI for a 24-byte aggregate in/out.
#[test]
fn public_library_abi_uses_manifest_ownership_and_preserves_c_layout() {
    use std::process::Output;
    fn assert_ok(output: Output) {
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    }

    let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("native-pub-{}", std::process::id()));
    fs::create_dir_all(&root).unwrap();
    for (name, stem) in [("a-b", "dash"), ("a_b", "under")] {
        let package = root.join(name);
        fs::create_dir_all(package.join("src")).unwrap();
        fs::write(package.join("Kamotsu.toml"), format!(
            "[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2027\"\n[toolchain]\nmakoto = \"0.1.0\"\n[library]\nmodules = [\"m\"]\n",
        )).unwrap();
        fs::write(package.join("src/m.mkt"), r#"fn hidden(value: u8) -> u8 { value }
pub fn select(dst: &mut u8, n: u8, src: &[u8], input: Triple) -> Triple {
    dst = if src.len() == 0 { hidden(n) } else { src[0] };
    input
}
"#).unwrap();
        fs::write(package.join("src/m.spec.mkt"), r#"pub struct Triple { pub a: u64, pub b: u64, pub c: u64 }
pub fn select(dst: &mut u8, n: u8, src: &[u8], input: Triple) -> Triple
    ensures result == input
    ensures src.len() > 0 ==> dst == src[0];
example select(0 => 7, 4, [7], Triple { a: 1, b: 2, c: 3 }) == Triple { a: 1, b: 2, c: 3 };
example select(0 => 4, 4, [7], Triple { a: 1, b: 2, c: 3 }) != Triple { a: 1, b: 2, c: 3 };
"#).unwrap();
        let path = package.to_str().unwrap();
        let (status, c, error) = makotoc(&["emit-c", "--library", "--release", path]);
        assert_eq!(status, 0, "{error}");
        let (status, header, error) = makotoc(&["emit-c", "--header", path]);
        assert_eq!(status, 0, "{error}");
        let (status, combined, log) = makotoc(&["--message-format", "json", "emit-c", "--library-json", "--release", path]);
        assert_eq!(status, 0, "{log}");
        let artifacts: serde_json::Value = serde_json::from_slice(&combined).unwrap();
        assert_eq!(artifacts["source"].as_str().unwrap().as_bytes(), c);
        assert_eq!(artifacts["header"].as_str().unwrap().as_bytes(), header);
        assert_eq!(log.matches("proof replay accepted all").count(), 1);
        if name == "a-b" {
            let (status, checked, error) = makotoc(&["emit-c", "--library", path]);
            assert_eq!(status, 0, "{error}");
            let (status, combined, error) = makotoc(&["emit-c", "--library-json", path]);
            assert_eq!(status, 0, "{error}");
            let artifacts: serde_json::Value = serde_json::from_slice(&combined).unwrap();
            assert_eq!(artifacts["source"].as_str().unwrap().as_bytes(), checked);
            assert_eq!(artifacts["header"].as_str().unwrap().as_bytes(), header);
        }
        assert!(!String::from_utf8_lossy(&header).contains("hidden"));
        assert!(!String::from_utf8_lossy(&c).contains("int main("));
        fs::write(root.join(format!("{stem}.c")), c).unwrap();
        fs::write(root.join(format!("{stem}.h")), header).unwrap();
    }

    fs::write(root.join("caller.c"), r#"
#include "dash.h"
#include "under.h"
#include "dash.h"
int main(void) {
    uint8_t dst = 0, octet = 97;
    makoto_x3_612d62_slice_uint8_t bytes = {&octet, 1};
    makoto_x3_612d62_s0 value = {1, 17, 311};
    makoto_x3_612d62_s0 first = makoto_x3_612d62_1m_select(&dst, 3, &bytes, value);
    if (dst != 97 || first.f0 != 1 || first.f1 != 17 || first.f2 != 311) return 1;
    makoto_3a_b_slice_uint8_t empty = {&octet, 0};
    makoto_3a_b_s0 other = {4, 5, 6};
    makoto_3a_b_s0 second = makoto_3a_b_1m_select(&dst, 3, &empty, other);
    return !(dst == 3 && second.f0 == 4 && second.f1 == 5 && second.f2 == 6);
}
"#).unwrap();
    assert_ok(Command::new("cc").current_dir(&root)
        .args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "dash.c", "under.c", "caller.c", "-o", "caller"])
        .output().unwrap());
    assert_ok(Command::new(root.join("caller")).output().unwrap());
    let (status, bytes, _) = makotoc(&["emit-c", "--header", transfer().to_str().unwrap()]);
    assert_ne!(status, 0);
    assert!(bytes.is_empty());

    // A genuine bad postcondition must also refuse both public output modes.
    let spec_path = root.join("a-b/src/m.spec.mkt");
    let invalid = fs::read_to_string(&spec_path).unwrap().replace("ensures result == input", "ensures false");
    fs::write(spec_path, invalid).unwrap();
    for option in ["--header", "--library", "--library-json"] {
        let (status, bytes, _) = makotoc(&["emit-c", option, root.join("a-b").to_str().unwrap()]);
        assert_ne!(status, 0);
        assert!(bytes.is_empty());
    }

    // Option-valued struct fields have no executable ABI in this language profile.
    let pkg = root.join("a-b");
    fs::write(pkg.join("src/m.mkt"), "pub fn make() -> Field { Field { value: Some(5) } }").unwrap();
    fs::write(pkg.join("src/m.spec.mkt"), r#"pub struct Field { value: Option<u8> }
spec fn expected() -> Field { Field { value: Some(5) } }
pub fn make() -> Field ensures result == expected();
example make() == expected();
example make() != Field { value: None };
"#).unwrap();
    for option in ["--header", "--library", "--library-json"] {
        let (status, bytes, err) = makotoc(&["emit-c", option, pkg.to_str().unwrap()]);
        assert_eq!(status, 1, "{err}");
        assert!(bytes.is_empty());
        assert!(err.contains("E0401"), "{err}");
    }
}
