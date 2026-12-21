//! Both comparison and replay compile a freshly generated Core theorem.
//! No source, module, path or checker argument comes from the saved proof.
use crate::{identity::KERNEL_VERSION, native::WorkDir};
use makoto_core::{equivalence::lean, FnId, Program};
use serde_json::{json, Value as Json};
use sha2::{Digest as _, Sha256};
use std::{
    fs,
    path::Path,
    process::{Command, Stdio},
};

pub(super) fn toolchain() -> Result<saniwa::Toolchain, String> {
    // Saniwa authenticates the full distribution, including leanchecker,
    // before running any part of it. Never use a package's elan override.
    saniwa::Toolchain::locate().map_err(tool_error)
}

pub(super) fn prove(p: &Program, a: FnId, b: FnId) -> Result<Json, String> {
    let (source, mut proof) = lean::generate(p, a, b)?;
    let tools = toolchain()?;
    let bin = tools.lean().parent().ok_or("invalid Lean installation")?;
    let scratch = std::env::temp_dir()
        .canonicalize()
        .and_then(|tmp| WorkDir::create(&tmp))
        .map_err(|e| format!("cannot create Lean workspace: {e}"))?;
    let dir = scratch.path().join("proof");
    let mut builder = fs::DirBuilder::new();
    #[cfg(unix)]
    std::os::unix::fs::DirBuilderExt::mode(&mut builder, 0o700);
    builder
        .create(&dir)
        .and_then(|()| fs::write(dir.join("MakotoEquivalent.lean"), &source))
        .map_err(|e| format!("cannot stage Lean theorem: {e}"))?;
    let output = run(
        bin,
        &dir,
        "lean",
        &[
            "-j1",
            "-Ddebug.skipKernelTC=false",
            "-DwarningAsError=true",
            "-o",
            "MakotoEquivalent.olean",
            "MakotoEquivalent.lean",
        ],
    )?;
    let axioms = allowed_axioms(&output)?;
    if run(bin, &dir, "leanchecker", &["--verbose", "MakotoEquivalent"])?
        != "replaying MakotoEquivalent\n"
    {
        return Err("leanchecker did not replay the generated module".into());
    }
    let kernel = tools.kernel_digest();
    if tools.remeasure_kernel().map_err(tool_error)? != kernel {
        return Err("Lean installation changed during verification".into());
    }
    proof["lean"] = json!({
        "protocol": "lean4-leanchecker-v1",
        "version": KERNEL_VERSION,
        "kernel_digest": kernel,
        "source_digest": format!("sha256:{:x}", Sha256::digest(source.as_bytes())),
        "theorem": "MakotoProof.equivalent",
        "axioms": axioms,
    });
    proof["domain"] = json!("all");
    proof["status"] = json!("proved");
    Ok(proof)
}

// The generator ends with `#print axioms MakotoProof.equivalent`. Require
// that exact theorem and the same dependency allowlist as Saniwa.
fn allowed_axioms(output: &str) -> Result<Vec<&str>, String> {
    if output == "'MakotoProof.equivalent' does not depend on any axioms\n" {
        return Ok(vec![]);
    }
    let mut axioms: Vec<_> = output
        .strip_prefix("'MakotoProof.equivalent' depends on axioms: [")
        .and_then(|s| s.strip_suffix("]\n"))
        .ok_or("missing or unexpected Lean theorem dependency report")?
        .split(", ")
        .collect();
    for &name in &axioms {
        if !matches!(name, "propext" | "Quot.sound" | "Classical.choice") {
            return Err(format!("unapproved Lean axiom: {name}"));
        }
    }
    axioms.sort_unstable();
    Ok(axioms)
}

#[test]
fn require_the_expected_theorem_and_only_standard_axioms() {
    let closed = "'MakotoProof.equivalent' does not depend on any axioms\n";
    assert!(allowed_axioms(closed).unwrap().is_empty());
    let standard =
        "'MakotoProof.equivalent' depends on axioms: [propext, Classical.choice, Quot.sound]\n";
    assert_eq!(
        allowed_axioms(standard).unwrap(),
        ["Classical.choice", "Quot.sound", "propext"]
    );
    for bad in [
        String::new(),
        closed.replace("equivalent", "other"),
        standard.replace("propext", "sorryAx"),
        standard.replace("propext", "custom"),
        format!("{closed}{standard}"),
    ] {
        assert!(allowed_axioms(&bad).is_err());
    }
}

fn tool_error(diagnostics: makoto_base::Diagnostics) -> String {
    diagnostics
        .iter()
        .map(|d| format!("{}: {}", d.code, d.message))
        .collect::<Vec<_>>()
        .join("\n")
}

fn run(bin: &Path, dir: &Path, name: &str, args: &[&str]) -> Result<String, String> {
    // leanchecker calls `lean --print-prefix` via PATH. Neither process
    // should see ambient Lean modules, Lake settings, or project files.
    let out = Command::new(bin.join(name))
        .current_dir(dir)
        .env_clear()
        .env(
            "PATH",
            std::env::join_paths([bin]).map_err(|e| e.to_string())?,
        )
        .env("LEAN_PATH", ".")
        .stdin(Stdio::null())
        .args(args)
        .output()
        .map_err(|e| format!("cannot run {name}: {e}"))?;
    if !out.status.success() || !out.stderr.is_empty() {
        let message: String = String::from_utf8_lossy(&out.stderr)
            .chars()
            .chain(String::from_utf8_lossy(&out.stdout).chars())
            .take(4096)
            .collect();
        return Err(format!(
            "Lean full-state verification failed in {name} ({}): {message}",
            out.status
        ));
    }
    String::from_utf8(out.stdout).map_err(|_| format!("invalid output from {name}"))
}
