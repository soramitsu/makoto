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

/// The host libraries measured so far in this process.
#[derive(Default)]
struct KeptHostLibraries {
    measured: makoto_cgen::HostLibraries,
    /// Set once a command passed plan approval: nothing more may be measured.
    sealed: bool,
}

impl KeptHostLibraries {
    /// The measured libraries of `needs`, and of nothing else this process measured:
    /// a process may plan several roots, and each root's identity must be the one it
    /// has alone. `prefixes` is consulted only when something is still unmeasured.
    fn libraries(
        &mut self,
        needs: makoto_cgen::HostNeeds,
        prefixes: impl FnOnce() -> makoto_cgen::HostPrefixes,
    ) -> Result<makoto_cgen::HostLibraries, Diagnostics> {
        if let Some(measured) = self.measured.restricted(needs) {
            return Ok(measured);
        }
        let mut out = Diagnostics::new();
        if self.sealed {
            out.push(Diagnostic::error(
                codes::PLAN_NOT_APPROVED,
                Span::DUMMY,
                "the checked native build needs a host library that the approved plan did not bind; nothing was linked",
            ));
            return Err(out);
        }
        match self.measured.extended(needs, &prefixes()) {
            Ok(measured) => {
                self.measured = measured;
                Ok(self.measured.restricted(needs).expect("an extension covers the needs it was made for"))
            }
            Err(details) => {
                out.push(
                    Diagnostic::error(codes::NATIVE_UNAVAILABLE, Span::DUMMY, "a host library of the checked native build is not available on this host")
                        .with_note("this is an infrastructure condition, not a verdict on the program"),
                );
                out.extend(details);
                Err(out)
            }
        }
    }
}

static HOST_LIBRARIES: std::sync::Mutex<Option<KeptHostLibraries>> = std::sync::Mutex::new(None);

fn kept_host_libraries<T>(use_kept: impl FnOnce(&mut KeptHostLibraries) -> T) -> T {
    let mut kept = HOST_LIBRARIES.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
    use_kept(kept.get_or_insert_with(KeptHostLibraries::default))
}

/// The installed libraries a checked native build links for `needs`: their headers and
/// static archives, measured by content. A library that cannot be found is an error.
///
/// Like the recipe, each file is measured at most once and the measurement is kept for
/// the process. A command that compared an approved plan before building therefore
/// builds against exactly the library bytes that plan bound: the build copies the kept
/// files and refuses a copy whose digest differs. After approval nothing more is
/// measured, so a build that needs a library the approved plan did not bind is refused.
///
/// The result holds what `needs` requires and no other library the process has
/// measured, so the identity of one root does not depend on the roots planned before it.
pub fn host_libraries(needs: makoto_cgen::HostNeeds) -> Result<makoto_cgen::HostLibraries, Diagnostics> {
    kept_host_libraries(|kept| kept.libraries(needs, makoto_cgen::HostPrefixes::from_environment))
}

/// A command passed plan approval. Its builds use only what was measured for the plan.
pub(crate) fn seal_host_libraries() {
    kept_host_libraries(|kept| kept.sealed = true);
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

/// Generate the public ABI from the source library's manifest and exact checked Core.
pub fn emit_library(verified: &VerifiedPackage<'_>, mode: Mode, header: bool) -> Result<String, Diagnostics> {
    let modules = verified.package().manifest.library.as_ref()
        .ok_or_else(|| crate::prove::one(codes::USAGE, "native library emission requires a [library] manifest"))?;
    makoto_cgen::emit_library(verified.program(), mode, modules, header)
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
        let libraries = host_libraries(makoto_cgen::HostNeeds::of_program(program))?;
        return makoto_cgen::build_checked_host(program, cases, recipe, &libraries, out_dir);
    }
    let c = if cases.is_empty() { makoto_cgen::emit_c(program, Mode::Checked)? } else { makoto_cgen::emit_test_suite(program, cases)? };
    makoto_cgen::build(&c, recipe, out_dir)
}

#[cfg(test)]
mod tests {
    use super::*;
    use makoto_cgen::{HostLibraries, HostNeeds, HostPrefixes};

    fn prefixes(name: &str) -> (PathBuf, HostPrefixes) {
        let root = std::env::temp_dir().join(format!("kamotsu-kept-host-libraries-{}-{name}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        for (path, bytes) in [
            ("ssl/include/openssl/ssl.h", "ssl"),
            ("ssl/include/openssl/evp.h", "evp"),
            ("ssl/lib/libcrypto.a", "crypto archive"),
            ("ssl/lib/libssl.a", "ssl archive"),
            ("blst/include/blst.h", "blst"),
            ("blst/include/blst_aux.h", "aux"),
            ("blst/lib/libblst.a", "blst archive"),
        ] {
            let path = root.join(path);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, bytes).unwrap();
        }
        let prefixes = HostPrefixes { openssl: vec![root.join("ssl")], blst: vec![root.join("blst")] };
        (root, prefixes)
    }

    const CRYPTO: HostNeeds = HostNeeds { tls: false, crypto: true, bls: false };
    const TLS: HostNeeds = HostNeeds { tls: true, crypto: false, bls: false };
    const BLS: HostNeeds = HostNeeds { tls: false, crypto: true, bls: true };

    /// One process plans every root of a workspace. A root that needs `libcrypto` alone
    /// has the identity it has in a process of its own, whatever was measured before it.
    #[test]
    fn a_root_binds_its_own_host_libraries_whatever_the_process_measured_before() {
        let (root, prefixes) = prefixes("roots");
        let alone = HostLibraries::measure(CRYPTO, &prefixes).unwrap();
        let mut kept = KeptHostLibraries::default();
        let first = kept.libraries(BLS.with(TLS), || prefixes.clone()).unwrap();
        assert_eq!(first.libraries().iter().map(|l| l.name).collect::<Vec<_>>(), ["blst", "openssl"]);
        assert_eq!(first.libraries()[1].libraries.len(), 2);
        // Everything is measured: a later root consults no prefix and gets its own part.
        let later = kept.libraries(CRYPTO, || panic!("measured again")).unwrap();
        assert_eq!(later, alone);
        assert_eq!(later.libraries().iter().map(|l| l.name).collect::<Vec<_>>(), ["openssl"]);
        assert_eq!(later.libraries()[0].libraries.keys().collect::<Vec<_>>(), ["lib/libcrypto.a"]);
        assert!(kept.libraries(HostNeeds::default(), || panic!("measured again")).unwrap().libraries().is_empty());
        // The other order gives the same identities.
        let mut kept = KeptHostLibraries::default();
        assert_eq!(kept.libraries(CRYPTO, || prefixes.clone()).unwrap(), alone);
        assert_eq!(kept.libraries(BLS.with(TLS), || prefixes.clone()).unwrap(), first);
        std::fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn after_approval_nothing_more_is_measured() {
        let (root, prefixes) = prefixes("sealed");
        let mut kept = KeptHostLibraries::default();
        let approved = kept.libraries(CRYPTO, || prefixes.clone()).unwrap();
        kept.sealed = true;
        // What the approved plan bound is still supplied, from the kept measurement.
        assert_eq!(kept.libraries(CRYPTO, || panic!("measured again")).unwrap(), approved);
        // A build that needs more is refused as an approval failure; no prefix is read.
        for needs in [TLS, BLS] {
            let refusal = kept.libraries(needs, || panic!("measured after approval")).unwrap_err();
            assert_eq!(refusal.iter().map(|d| d.code.as_str()).collect::<Vec<_>>(), [codes::PLAN_NOT_APPROVED]);
            assert!(refusal.iter().any(|d| d.message.contains("the approved plan did not bind")), "{refusal:?}");
        }
        // Without approval a missing library is an infrastructure condition.
        std::fs::remove_file(root.join("blst/lib/libblst.a")).unwrap();
        let mut kept = KeptHostLibraries::default();
        let missing = kept.libraries(BLS, || prefixes.clone()).unwrap_err();
        assert_eq!(missing.iter().next().unwrap().code, codes::NATIVE_UNAVAILABLE);
        // The failed measurement is not kept: nothing was recorded as measured.
        assert!(kept.measured.libraries().is_empty());
        std::fs::remove_dir_all(root).unwrap();
    }
}
