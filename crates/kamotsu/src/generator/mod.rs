//! A content-pinned, deterministic source generator. The interpreter sees only
//! named byte buffers. Only the trusted publisher can touch package files.
#[cfg(unix)]
mod fs;
#[cfg(windows)]
#[path = "windows_fs.rs"]
mod fs;
mod wasm;

use crate::commands::{Ctx, FAILURE, SUCCESS};
use crate::{codes, package, sources};
use makoto_base::{Diagnostic, FileId, SourceMap, Span};
use ofuda::Generator;
use serde_json::json;
use sha2::{Digest as _, Sha256};
use std::collections::BTreeMap;
use std::path::Path;

const INPUT_LIMIT: usize = wasm::MAX_INPUT_BYTES;

pub enum Mode {
    Write,
    Check,
    InputsDigest,
}

pub(crate) fn read_file(dir: &Path, path: &str) -> Result<Vec<u8>, String> {
    fs::directory(dir)
        .and_then(|root| fs::read_at(&root, path))
        .map_err(|e| format!("cannot read generator file {path}: {e}"))
}

pub(crate) fn collect_inputs(
    recipe: &Generator,
    mut read: impl FnMut(&str) -> Result<Vec<u8>, String>,
) -> Result<BTreeMap<String, Vec<u8>>, String> {
    let mut inputs = BTreeMap::new();
    let mut remaining = INPUT_LIMIT;
    for name in &recipe.inputs {
        let bytes = read(name)?;
        remaining = remaining
            .checked_sub(bytes.len())
            .ok_or("generator inputs exceed 32 MiB")?;
        inputs.insert(name.clone(), bytes);
    }
    Ok(inputs)
}

pub(crate) fn inputs_digest(inputs: &BTreeMap<String, Vec<u8>>) -> String {
    let mut hash = Sha256::new();
    hash.update(b"kamotsu.generator.inputs.v1\0");
    for (name, bytes) in inputs {
        hash.update(name.as_bytes());
        hash.update([0]);
        hash.update(Sha256::digest(bytes));
    }
    format!("{:x}", hash.finalize())
}

pub(crate) fn execute(
    recipe: &Generator,
    tool: &[u8],
    inputs: &BTreeMap<String, Vec<u8>>,
) -> Result<BTreeMap<String, Vec<u8>>, String> {
    let actual = format!("{:x}", Sha256::digest(tool));
    if actual != recipe.tool_sha256 {
        return Err(format!(
            "generator tool SHA-256 mismatch for {}: expected {}, found {actual}",
            recipe.tool, recipe.tool_sha256
        ));
    }
    if inputs.keys().ne(recipe.inputs.iter()) {
        return Err("generator input files differ from the declared paths".into());
    }
    let digest = inputs_digest(inputs);
    if digest != recipe.inputs_sha256 {
        return Err(format!(
            "generator input SHA-256 mismatch: expected {}, found {digest}",
            recipe.inputs_sha256
        ));
    }
    let outputs = wasm::run(tool, inputs, &recipe.outputs)?;
    if outputs.keys().ne(recipe.outputs.iter()) {
        return Err("generator did not produce exactly the declared outputs".into());
    }
    Ok(outputs)
}

pub fn command(ctx: &Ctx, mode: Mode) -> i32 {
    match generate(ctx, mode) {
        Ok(()) => SUCCESS,
        Err(message) => {
            ctx.reporter.diagnostic(
                &Diagnostic::error(codes::SOURCE, Span::DUMMY, message),
                &SourceMap::new(),
            );
            FAILURE
        }
    }
}

fn report_pin(ctx: &Ctx, inputs: &BTreeMap<String, Vec<u8>>) {
    let digest = inputs_digest(inputs);
    if ctx.reporter.format() == crate::report::Format::Human {
        ctx.reporter.text(format!("{digest}\n"));
    } else {
        ctx.reporter
            .record("generator-inputs", json!({"inputs_sha256":digest}));
    }
}

fn report(ctx: &Ctx, recipe: &Generator, changed: Option<usize>) {
    let message = match changed {
        Some(n) => format!(
            "reproduced {} generated sources, updated {n}",
            recipe.outputs.len()
        ),
        None => format!("checked {} generated sources", recipe.outputs.len()),
    };
    ctx.reporter.status("Kamotsu", message);
    ctx.reporter.record(
        "generator",
        json!({"tool":recipe.tool,"tool_sha256":recipe.tool_sha256,
        "inputs_sha256":recipe.inputs_sha256, "outputs":recipe.outputs,"updated":changed}),
    );
}

fn generate(ctx: &Ctx, mode: Mode) -> Result<(), String> {
    let root = fs::directory(&ctx.root).map_err(|e| e.to_string())?;
    let _lock = fs::lock(&root, matches!(mode, Mode::Write))
    .map_err(|e| format!("cannot lock package directory: {e}"))?;

    if let Some(lock) = sources::SourceLock::read_optional(&ctx.root)? {
        if matches!(mode, Mode::Write) && !lock.is_editable() {
            return Err("this root uses immutable pinned sources; run generate --check here or generate in an editable checkout".into());
        }
        return generate_graph(ctx, mode, &root);
    }

    let read =
        |name: &str| fs::read_at(&root, name).map_err(|e| format!("cannot read {name}: {e}"));
    let bytes = read("Kamotsu.toml")?;
    let text = std::str::from_utf8(&bytes).map_err(|e| format!("Kamotsu.toml: {e}"))?;
    let mut map = SourceMap::new();
    let id: FileId = map.add("Kamotsu.toml", text);
    let manifest = ofuda::parse_manifest(text, id).map_err(|e| e.render(&map))?;
    manifest
        .check_toolchain(crate::identity::MAKOTO_VERSION)
        .map_err(|e| e.render(&map))?;
    let recipe = manifest
        .generator
        .as_ref()
        .ok_or("package has no [generator] declaration")?;
    let inputs = collect_inputs(recipe, read)?;
    if matches!(mode, Mode::InputsDigest) {
        report_pin(ctx, &inputs);
        return Ok(());
    }
    let outputs = execute(recipe, &read(&recipe.tool)?, &inputs)?;
    if matches!(mode, Mode::Write) {
        let changed = fs::publish(&root, &outputs)
            .map_err(|e| format!("cannot publish generated sources: {e}"))?;
        report(ctx, recipe, Some(changed));
    } else {
        for (name, expected) in outputs {
            if read(&name)? != expected {
                return Err(format!("generated source {name} differs from the pinned generator output; run kamotsu generate"));
            }
        }
        report(ctx, recipe, None);
    }
    Ok(())
}

fn generate_graph(ctx: &Ctx, mode: Mode, root: &fs::Directory) -> Result<(), String> {
    let graph = package::graph::discover_for_generate(&ctx.root)
        .map_err(|e| e.diagnostics.render(&e.map))?;
    let node = &graph.nodes[&graph.root];
    let recipe = node.manifest.generator.as_ref().ok_or("package has no [generator] declaration")?;
    let files = node.generator_files.as_ref().ok_or("missing generator inputs")?;
    match mode {
        Mode::InputsDigest => report_pin(ctx, &files.inputs),
        Mode::Check => {
            node.check_generated().map_err(|e| e.diagnostics.render(&e.map))?;
            report(ctx, recipe, None);
        }
        Mode::Write => {
            let outputs = execute(recipe, &files.tool, &files.inputs)?;
            let changed = fs::publish(root, &outputs)
                .map_err(|e| format!("cannot publish generated sources: {e}"))?;
            report(ctx, recipe, Some(changed));
        }
    }
    Ok(())
}
