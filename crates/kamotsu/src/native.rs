//! The bootstrap back end as Kamotsu drives it (`kotowari/05-toolchain.md` §7): restricted C11
//! generated from Core by a trusted emitter, compiled and linked under the toolchain's own
//! recipe, with the linked imports checked. Native code generation is trusted at stage S0.
//! The compiler verifies the source before emission and releases check native reproduction.
//!
//! Also the harnesses of `kamotsu test --native` (see [`harness`]).

pub mod harness;

use crate::codes;
use crate::compiler::VerifiedPackage;
use makoto_base::{Diagnostic, Diagnostics, Digest, Span};
use makoto_cgen::{Mode, Recipe, Target};
use makoto_core::Program;
use ofuda::ofuda::{ToolRecord, Tools};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

pub(crate) struct WorkDir(PathBuf);

impl WorkDir {
    pub fn create(parent: &Path) -> std::io::Result<Self> {
        static NEXT_RUN: AtomicU64 = AtomicU64::new(0);
        std::fs::create_dir_all(parent)?;
        loop {
            let id = NEXT_RUN.fetch_add(1, Ordering::Relaxed);
            let path = parent.join(format!("run-{}-{id}", std::process::id()));
            match std::fs::create_dir(&path) {
                Ok(()) => return Ok(Self(path)),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(e),
            }
        }
    }

    pub fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for WorkDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// What a native build established.
#[derive(Clone, Debug)]
pub struct NativeBuild {
    pub generated_c: Digest,
    pub recipe_id: String,
    pub recipe_digest: Digest,
    pub tools: Tools,
    pub artifact: Digest,
    pub size: u64,
    /// Where the executable was published by the back end.
    pub path: PathBuf,
}

/// Select the toolchain's own recipe for the 0.1 target. Failing to find the native tools is
/// [`codes::NATIVE_UNAVAILABLE`] (infrastructure).
///
/// The first successful measurement is kept for the rest of the process. A command that
/// compared an approved plan before building (`--expect-plan`) therefore builds with exactly
/// the tool identities that plan bound, and no command measures the tools twice. A failed
/// measurement is not kept.
pub fn recipe() -> Result<Recipe, Diagnostics> {
    static MEASURED: std::sync::OnceLock<Recipe> = std::sync::OnceLock::new();
    if let Some(recipe) = MEASURED.get() {
        return Ok(recipe.clone());
    }
    let recipe = measure()?;
    Ok(MEASURED.get_or_init(|| recipe).clone())
}

fn measure() -> Result<Recipe, Diagnostics> {
    Recipe::for_target(Target::Arm64AppleMacos).map_err(|d| {
        let mut out = Diagnostics::new();
        out.push(
            Diagnostic::error(codes::NATIVE_UNAVAILABLE, Span::DUMMY, "the native tool environment of recipe cc-macos-arm64/1 is not available on this host")
                .with_note("this is an infrastructure condition, not a verdict on the program"),
        );
        out.extend(d);
        out
    })
}

/// The tool identities as the Ofuda records them.
pub fn tools(r: &Recipe) -> Tools {
    let t = r.tools();
    let rec = |x: &makoto_cgen::ToolIdentity| ToolRecord { version: x.version.clone(), digest: x.digest };
    Tools { cc: rec(&t.cc), linker: rec(&t.linker), sdk: rec(&t.sdk) }
}

/// Generate C from a proof-admitted compiler input.
pub fn emit(verified: &VerifiedPackage<'_>, mode: Mode) -> Result<String, Diagnostics> {
    makoto_cgen::emit_c(verified.program(), mode)
}

/// Generate C and build it under `recipe` into `out_dir`.
pub(crate) fn build(verified: &VerifiedPackage<'_>, mode: Mode, recipe: &Recipe, out_dir: &Path) -> Result<NativeBuild, Diagnostics> {
    let c = emit(verified, mode)?;
    build_c(&c, recipe, out_dir)
}

/// Build already generated C under `recipe` into `out_dir`.
pub(crate) fn build_c(c: &str, recipe: &Recipe, out_dir: &Path) -> Result<NativeBuild, Diagnostics> {
    std::fs::create_dir_all(out_dir).map_err(|e| crate::prove::one(codes::IO, format!("cannot create `{}`: {e}", out_dir.display())))?;
    let a = makoto_cgen::build(c, recipe, out_dir)?;
    Ok(NativeBuild {
        generated_c: a.generated_c,
        recipe_id: recipe.id().to_string(),
        recipe_digest: recipe.digest(),
        tools: tools(recipe),
        artifact: a.digest,
        size: a.size,
        path: a.path,
    })
}

pub(crate) fn uses_scratch(program: &Program) -> bool {
    program.fns.iter().any(|f| f.body.as_ref().is_some_and(needs_scratch))
}

fn needs_scratch(block: &makoto_core::Block) -> bool {
    use makoto_core::{Arg, StmtKind};
    block.iter().any(|stmt| match &stmt.kind {
        StmtKind::Call { args, .. } => args.iter().any(|a| matches!(a, Arg::Scratch(_))),
        StmtKind::If { then_block, else_block, .. } => needs_scratch(then_block) || needs_scratch(else_block),
        StmtKind::While { head, body, .. } => needs_scratch(head) || needs_scratch(body),
        StmtKind::Switch { arms, .. } => arms.iter().any(|arm| needs_scratch(&arm.body)),
        _ => false,
    })
}

/// Build a proof-admitted executable with runtime safety checks retained.
pub(crate) fn build_checked(verified: &VerifiedPackage<'_>, recipe: &Recipe, out_dir: &Path) -> Result<makoto_cgen::Artifact, Diagnostics> {
    build_checked_core(verified.program(), &[], recipe, out_dir)
}

// The compiler also uses this for its own synthetic harnesses over a proved package.
fn build_checked_core(program: &Program, cases: &[makoto_core::FnId], recipe: &Recipe, out_dir: &Path) -> Result<makoto_cgen::Artifact, Diagnostics> {
    if program.fns.iter().any(|f| matches!(f.intrinsic, Some(makoto_core::Intrinsic::Host(op)) if op.needs_external_runtime())) {
        return makoto_cgen::build_checked_host(program, cases, recipe, out_dir);
    }
    let c = if cases.is_empty() { makoto_cgen::emit_c(program, Mode::Checked)? } else { makoto_cgen::emit_test_suite(program, cases)? };
    makoto_cgen::build(&c, recipe, out_dir)
}
