//! The bootstrap back end as Kamotsu drives it (`kotowari/05-toolchain.md` §7): restricted C11
//! generated from Core by a trusted emitter, compiled and linked under the toolchain's own
//! recipe, with the linked imports checked. Nothing here is validated or verified: native
//! code is *generated* at stage S0 and checked only by reproduction (`trusted-native-rebuild`).
//!
//! Also the harnesses of `kamotsu test --native` (see [`harness`]).

pub mod harness;

use crate::codes;
use makoto_base::{Diagnostic, Diagnostics, Digest, Span};
use makoto_cgen::{Mode, Recipe, Target};
use makoto_core::Program;
use ofuda::ofuda::{ToolRecord, Tools};
use std::path::{Path, PathBuf};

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
pub fn recipe() -> Result<Recipe, Diagnostics> {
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

/// Generate C for `program` in `mode`.
pub fn emit(program: &Program, mode: Mode) -> Result<String, Diagnostics> {
    makoto_cgen::emit_c(program, mode)
}

/// Generate C and build it under `recipe` into `out_dir`.
pub fn build(program: &Program, mode: Mode, recipe: &Recipe, out_dir: &Path) -> Result<NativeBuild, Diagnostics> {
    let c = emit(program, mode)?;
    build_c(&c, recipe, out_dir)
}

/// Build already generated C under `recipe` into `out_dir`.
pub fn build_c(c: &str, recipe: &Recipe, out_dir: &Path) -> Result<NativeBuild, Diagnostics> {
    std::fs::create_dir_all(out_dir).map_err(|e| crate::prove::one(codes::IO, format!("cannot create `{}`: {e}", out_dir.display())))?;
    let a = makoto_cgen::build(c, recipe, out_dir)?;
    Ok(NativeBuild {
        generated_c: makoto_cgen::generated_c_digest(c),
        recipe_id: recipe.id().to_string(),
        recipe_digest: recipe.digest(),
        tools: tools(recipe),
        artifact: a.digest,
        size: a.size,
        path: a.path,
    })
}
