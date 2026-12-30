//! The bootstrap back end as Kamotsu drives it (`kotowari/05-toolchain.md` §7): restricted C11
//! generated from Core by a trusted emitter, compiled and linked under the toolchain's own
//! recipe, with the linked imports checked. Native code generation is trusted at stage S0.
//! The compiler verifies the source before emission and releases check native reproduction.
//!
//! Also the harnesses of `kamotsu test --native` (see [`harness`]).

pub(crate) mod artifact;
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
        let builder = std::fs::DirBuilder::new();
        #[cfg(unix)]
        let builder = {
            use std::os::unix::fs::DirBuilderExt;
            let mut builder = builder;
            builder.mode(0o700);
            builder
        };
        loop {
            let id = NEXT_RUN.fetch_add(1, Ordering::Relaxed);
            let path = parent.join(format!("run-{}-{id}", std::process::id()));
            match builder.create(&path) {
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
    pub target: Target,
    pub generated_c: Digest,
    pub recipe_id: String,
    pub recipe_digest: Digest,
    pub tools: Tools,
    pub artifact: Digest,
    pub size: u64,
    /// Where the executable was published by the back end.
    pub path: PathBuf,
}

/// Select the toolchain's own recipe for this host. Failing to find the native tools is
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

/// Resolve the planned recipe from locally measured inputs only. An approved
/// invocation can reuse its measurement but cannot extend it after approval.
/// `needs` are those the plan record binds (`PlanRecord::bound_needs`).
pub(crate) fn planned_recipe(services: bool, needs: makoto_cgen::HostNeeds) -> Result<Recipe, Diagnostics> {
    let base = recipe()?;
    if services {
        base.with_services_runtime(planned_libraries(true, needs)?)
    } else {
        Ok(base)
    }
}

/// Both independent verification and the two release builds select from the
/// regenerated program. No field of the presented certificate selects a linker.
pub(crate) fn release_recipe(verified: &VerifiedPackage<'_>, base: Recipe) -> Result<Recipe, Diagnostics> {
    let needs = makoto_cgen::HostNeeds::of_program(verified.program());
    if !verified.package().language().is_02() || !needs.runtime() {
        return Ok(base);
    }
    makoto_cgen::check_target(verified.program(), base.target())?;
    // The static OpenSSL provider of macOS and Linux holds no blst: a release that signs
    // with BLS stays refused there.
    let supported = base.target().is_windows() || needs == makoto_cgen::HostNeeds::thread() || needs.within_unix_provider();
    if !supported || verified.package().manifest.runtime_config().is_none() {
        return Err(crate::prove::one(codes::NATIVE_UNAVAILABLE,
            "services releases require a runtime grant and a supported native recipe for every host operation"));
    }
    base.with_services_runtime(planned_libraries(true, needs)?)
}

/// The runtime components of a release whose program has `needs` within the static OpenSSL
/// provider of macOS and Linux. The provider is the one the release links, from the same
/// kept measurement. No native tool runs, so source replay can use this.
pub(crate) fn provider_components(needs: makoto_cgen::HostNeeds) -> Result<Vec<(&'static str, Digest)>, Diagnostics> {
    kept_host_libraries(true, |kept| {
        kept.provide(needs, makoto_cgen::HostLibraries::with_unix_provider)?;
        kept.measured.restricted(needs).ok_or_else(unapproved)?.provider_release_components()
    })
}

fn measure() -> Result<Recipe, Diagnostics> {
    let target = Target::native().ok_or_else(|| crate::prove::one(
        codes::NATIVE_UNAVAILABLE,
        format!("no native release recipe for {} on {}", std::env::consts::ARCH, std::env::consts::OS),
    ))?;
    Recipe::for_target(target).map_err(|d| {
        let mut out = Diagnostics::new();
        out.push(
            Diagnostic::error(codes::NATIVE_UNAVAILABLE, Span::DUMMY, format!("cannot load the native tool environment for recipe {}", target.recipe_id())),
        );
        out.extend(d);
        out
    })
}

fn unapproved() -> Diagnostics {
    crate::prove::one(
        codes::PLAN_NOT_APPROVED,
        "the checked native build needs a host library or a header of the host runtime that the approved plan did not bind; nothing was linked",
    )
}

/// The host libraries measured so far in this process, for one kind of build.
#[derive(Default)]
struct KeptHostLibraries {
    measured: makoto_cgen::HostLibraries,
    /// Set once a command passed plan approval: nothing more may be measured.
    sealed: bool,
}

impl KeptHostLibraries {
    /// A command passed plan approval of a record that binds the host inputs of `bound`,
    /// which is no need at all for a record without host inputs. Nothing more is
    /// measured, and what the process measured for another root is dropped: the builds
    /// that follow read only what the approved record binds.
    fn seal(&mut self, bound: makoto_cgen::HostNeeds) {
        self.measured = self.measured.restricted(bound).unwrap_or_default();
        self.sealed = true;
    }

    /// Measure the static OpenSSL provider of macOS and Linux when `needs` is within it and
    /// it is not measured yet. After approval nothing is measured.
    fn provide(
        &mut self,
        needs: makoto_cgen::HostNeeds,
        provider: impl FnOnce(&makoto_cgen::HostLibraries) -> Result<makoto_cgen::HostLibraries, Diagnostics>,
    ) -> Result<(), Diagnostics> {
        if needs.within_unix_provider() && !self.sealed && self.measured.restricted(needs).is_none() {
            self.measured = provider(&self.measured)?;
        }
        Ok(())
    }

    /// What was measured for `needs`, and nothing else this process measured: a process
    /// may plan several roots, and each root's identity must be the one it has alone.
    /// `prefixes` and `inventory` are consulted only when something `needs` requires is
    /// still unmeasured: a library, or the headers of a unit of the host runtime.
    fn libraries(
        &mut self,
        needs: makoto_cgen::HostNeeds,
        prefixes: impl FnOnce() -> makoto_cgen::HostPrefixes,
        inventory: impl FnOnce(&makoto_cgen::HostLibraries) -> Result<makoto_cgen::HostLibraries, Diagnostics>,
    ) -> Result<makoto_cgen::HostLibraries, Diagnostics> {
        if let Some(measured) = self.measured.restricted(needs).filter(makoto_cgen::HostLibraries::binds_runtime) {
            return Ok(measured);
        }
        if self.sealed {
            return Err(unapproved());
        }
        let mut out = Diagnostics::new();
        match self.measured.extended(needs, &prefixes()).and_then(|libraries| inventory(&libraries)) {
            Ok(measured) => {
                self.measured = measured;
                Ok(self.measured.restricted(needs).expect("an extension covers the needs it was made for"))
            }
            Err(details) => {
                out.push(
                    Diagnostic::error(codes::NATIVE_UNAVAILABLE, Span::DUMMY, "a host library or the host runtime of the checked native build cannot be measured on this host")
                        .with_note("this is an infrastructure condition, not a verdict on the program"),
                );
                out.extend(details);
                Err(out)
            }
        }
    }
}

/// The measurements of a process. On macOS a checked build links the installed OpenSSL and
/// a release links the static provider. They are two measurements, sealed apart, and
/// neither is ever used for the other. Elsewhere both kinds of build link the same files
/// and share one measurement.
#[derive(Default)]
struct KeptBuilds {
    checked: KeptHostLibraries,
    release: KeptHostLibraries,
}

impl KeptBuilds {
    fn of(&mut self, release: bool) -> &mut KeptHostLibraries {
        if release && cfg!(target_os = "macos") { &mut self.release } else { &mut self.checked }
    }

    /// Seal what the process may still use after a plan of one kind of build was approved.
    /// The approved record binds nothing of the other kind, so none of it is supplied.
    fn seal(&mut self, release: bool, bound: makoto_cgen::HostNeeds) {
        if cfg!(target_os = "macos") {
            self.of(!release).seal(makoto_cgen::HostNeeds::default());
        }
        self.of(release).seal(bound);
    }
}

static HOST_LIBRARIES: std::sync::Mutex<Option<KeptBuilds>> = std::sync::Mutex::new(None);

fn kept_builds<T>(use_kept: impl FnOnce(&mut KeptBuilds) -> T) -> T {
    let mut kept = HOST_LIBRARIES.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
    use_kept(kept.get_or_insert_with(KeptBuilds::default))
}

fn kept_host_libraries<T>(release: bool, use_kept: impl FnOnce(&mut KeptHostLibraries) -> T) -> T {
    kept_builds(|kept| use_kept(kept.of(release)))
}

/// What a checked native build reads beyond the recipe for `needs`: the headers and
/// static archives of the installed libraries it links, and the SDK and compiler
/// headers its host runtime includes, all measured by content. A library that cannot be
/// found is an error.
///
/// Like the recipe, each file is measured at most once and the measurement is kept for
/// the process. A command that compared an approved plan before building therefore
/// builds against exactly the library bytes that plan bound: the build copies the kept
/// files and refuses a copy whose digest differs. After approval nothing more is
/// measured, so a build that needs a library the approved plan did not bind is refused.
///
/// The result holds what `needs` requires and nothing else the process has measured,
/// so the identity of one root does not depend on the roots planned before it.
pub fn host_libraries(needs: makoto_cgen::HostNeeds) -> Result<makoto_cgen::HostLibraries, Diagnostics> {
    planned_libraries(false, needs)
}

/// As [`host_libraries`], for a checked build or for a `release`. TLS and cryptography come
/// from the static OpenSSL provider in every Linux build and in a macOS release
/// (`kotowari/05-toolchain.md` §11.6).
pub(crate) fn planned_libraries(release: bool, needs: makoto_cgen::HostNeeds) -> Result<makoto_cgen::HostLibraries, Diagnostics> {
    kept_host_libraries(release, |kept| {
        if cfg!(windows) && (needs.crypto() || needs.tls()) && !kept.sealed
            && kept.measured.restricted(needs).is_none()
        {
            kept.measured = makoto_cgen::HostLibraries::windows_provider()?;
        }
        if cfg!(target_os = "linux") || release && cfg!(target_os = "macos") {
            kept.provide(needs, makoto_cgen::HostLibraries::with_unix_provider)?;
        }
        // The runtime's units are inventoried with the recipe's compiler, against the
        // measured library headers.
        kept.libraries(needs, makoto_cgen::HostPrefixes::from_environment, |libraries| libraries.inventoried(needs, &recipe()?))
    })
}

/// A command passed plan approval of a record that binds the host inputs of `bound`, for a
/// `release` or for checked builds. Its builds use only what that record binds.
pub(crate) fn seal_host_libraries(release: bool, bound: makoto_cgen::HostNeeds) {
    kept_builds(|kept| kept.seal(release, bound));
}

/// The tool identities as the Ofuda records them.
pub fn tools(r: &Recipe) -> Tools {
    let t = r.tools();
    let rec = |x: &makoto_cgen::ToolIdentity| ToolRecord { version: x.version.clone(), digest: x.digest };
    Tools { cc: rec(&t.cc), linker: rec(&t.linker), sdk: rec(&t.sdk) }
}

/// Generate C from a proof-admitted compiler input, for a build on `target` (`None`: C that no
/// recipe of this host will build, as `makotoc emit-c` on a host without one). [0.2] A program
/// the target's recipe cannot build is refused first (`C0721`: `thread` or a host effect on a
/// target without the host runtime); the manifest's `[runtime]` values go into the `main` of a
/// program that starts the host runtime. Scheduling follows the target of the recipe.
pub fn emit(verified: &VerifiedPackage<'_>, mode: Mode, target: Option<Target>) -> Result<String, Diagnostics> {
    emit_tuned(verified, mode, target, makoto_cgen::target::Target::from_recipe(target))
}

/// Scheduling is independent of the host runtime and its capability checks.
pub fn emit_tuned(
    verified: &VerifiedPackage<'_>, mode: Mode, host: Option<Target>, tune: makoto_cgen::target::Target,
) -> Result<String, Diagnostics> {
    if let Some(target) = host {
        makoto_cgen::check_target(verified.program(), target)?;
    }
    makoto_cgen::emit_c_with_runtime_for_target(
        verified.program(), mode, &crate::compiler::runtime_of(verified.package()), tune,
    )
}

fn library_modules<'a>(verified: &VerifiedPackage<'a>) -> Result<&'a std::collections::BTreeSet<String>, Diagnostics> {
    verified.package().manifest.library.as_ref()
        .ok_or_else(|| crate::prove::one(codes::USAGE, "native library emission requires a [library] manifest"))
}

/// Generate the public ABI from the source library's manifest and exact checked Core.
pub fn emit_library(verified: &VerifiedPackage<'_>, mode: Mode, header: bool) -> Result<String, Diagnostics> {
    makoto_cgen::emit_library(verified.program(), mode, library_modules(verified)?, header)
}

/// Generate both C artifacts from one proof-admitted package snapshot.
pub fn emit_library_pair(verified: &VerifiedPackage<'_>, mode: Mode) -> Result<(String, String), Diagnostics> {
    makoto_cgen::emit_library_pair(verified.program(), mode, library_modules(verified)?)
}

pub fn emit_library_pair_tuned(
    verified: &VerifiedPackage<'_>, mode: Mode, tune: makoto_cgen::target::Target,
) -> Result<(String, String), Diagnostics> {
    makoto_cgen::emit_library_pair_for_target(verified.program(), mode, library_modules(verified)?, tune)
}

/// Emit both device helpers and the C pair from the same verified snapshot.
pub fn emit_library_bundle(
    verified: &VerifiedPackage<'_>, mode: Mode, tune: makoto_cgen::target::Target,
) -> Result<makoto_cgen::LibraryBundle, Diagnostics> {
    makoto_cgen::emit_library_bundle(verified.program(), mode, library_modules(verified)?, tune)
}

/// Generate C and build it under `recipe` into `out_dir`.
pub(crate) fn build(verified: &VerifiedPackage<'_>, mode: Mode, recipe: &Recipe, out_dir: &Path) -> Result<NativeBuild, Diagnostics> {
    let c = emit(verified, mode, Some(recipe.target()))?;
    if mode == Mode::Release {
        build_c(&c, &release_recipe(verified, recipe.clone())?, out_dir)
    } else {
        build_c(&c, recipe, out_dir)
    }
}

/// Build already generated C under `recipe` into `out_dir`.
pub(crate) fn build_c(c: &str, recipe: &Recipe, out_dir: &Path) -> Result<NativeBuild, Diagnostics> {
    std::fs::create_dir_all(out_dir).map_err(|e| crate::prove::one(codes::IO, format!("cannot create `{}`: {e}", out_dir.display())))?;
    let a = makoto_cgen::build(c, recipe, out_dir)?;
    Ok(NativeBuild {
        target: recipe.target(),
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

/// Build a proof-admitted executable with runtime safety checks retained, with the
/// manifest's `[runtime]` values (ch. 05 §11.1).
pub(crate) fn build_checked(verified: &VerifiedPackage<'_>, recipe: &Recipe, out_dir: &Path) -> Result<makoto_cgen::Artifact, Diagnostics> {
    build_checked_with(verified.program(), &[], &crate::compiler::runtime_of(verified.package()), recipe, out_dir)
}

// A synthetic suite with no package behind it: the default `[runtime]` values. Used only by
// the Linux recipe comparison test.
#[cfg(all(test, target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
fn build_checked_core(program: &Program, cases: &[makoto_core::FnId], recipe: &Recipe, out_dir: &Path) -> Result<makoto_cgen::Artifact, Diagnostics> {
    build_checked_with(program, cases, &makoto_cgen::Runtime::default(), recipe, out_dir)
}

/// Build `program` (with `cases`, a checked test suite) for `recipe`, with `runtime` the
/// `[runtime]` values of the package it comes from, including suites using the host runtime.
pub(crate) fn build_checked_with(
    program: &Program,
    cases: &[makoto_core::FnId],
    runtime: &makoto_cgen::Runtime,
    recipe: &Recipe,
    out_dir: &Path,
) -> Result<makoto_cgen::Artifact, Diagnostics> {
    makoto_cgen::check_target(program, recipe.target())?;
    // A 0.1 program needs the host runtime exactly when it calls an external host operation;
    // a 0.2 program with the `thread` effect needs it too (it starts through `mk_rt_main`).
    let needs = makoto_cgen::HostNeeds::of_program(program);
    if needs.runtime() {
        let libraries = host_libraries(needs)?;
        return if cases.is_empty() {
            makoto_cgen::recipe::build_checked_host_with_runtime(program, runtime, recipe, &libraries, out_dir)
        } else {
            makoto_cgen::recipe::build_checked_suite(program, cases, runtime, recipe, &libraries, out_dir, None)
        };
    }
    let c = if cases.is_empty() {
        makoto_cgen::emit_c_with_runtime(program, Mode::Checked, runtime)?
    } else {
        makoto_cgen::emit_test_suite_with_runtime(program, cases, runtime)?
    };
    makoto_cgen::build(&c, recipe, out_dir)
}

#[cfg(test)]
mod tests {
    use super::*;
    use makoto_cgen::{HostLibraries, HostNeeds, HostPrefixes};
    use makoto_core::HostOp;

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

    // The needs of a program with one operation of each kind.
    fn of_files() -> HostNeeds {
        HostNeeds::of(HostOp::Open)
    }

    fn of_crypto() -> HostNeeds {
        HostNeeds::of(HostOp::ChachaSeal)
    }

    fn of_tls() -> HostNeeds {
        HostNeeds::of(HostOp::TlsVerified)
    }

    fn of_bls() -> HostNeeds {
        HostNeeds::of(HostOp::BlsSign)
    }

    /// The header inventory these tests record: the native tools are not consulted.
    fn inventory(needs: HostNeeds) -> impl FnOnce(&HostLibraries) -> Result<HostLibraries, Diagnostics> {
        move |libraries| libraries.with_stand_in_inventory(needs, b"headers")
    }

    fn inventoried_again(_: &HostLibraries) -> Result<HostLibraries, Diagnostics> {
        panic!("inventoried again")
    }

    /// One process plans every root of a workspace. A root that needs `libcrypto` alone
    /// has the identity it has in a process of its own, whatever was measured before it.
    #[test]
    fn a_root_binds_its_own_host_libraries_whatever_the_process_measured_before() {
        let (root, prefixes) = prefixes("roots");
        let alone = HostLibraries::measure(of_crypto(), &prefixes).and_then(|measured| inventory(of_crypto())(&measured)).unwrap();
        let files = HostLibraries::measure(of_files(), &prefixes).and_then(|measured| inventory(of_files())(&measured)).unwrap();
        let mut kept = KeptHostLibraries::default();
        let all = of_bls().with(of_tls());
        let first = kept.libraries(all, || prefixes.clone(), inventory(all)).unwrap();
        assert_eq!(first.libraries().iter().map(|l| l.name).collect::<Vec<_>>(), ["blst", "openssl"]);
        assert_eq!(first.libraries()[1].libraries.len(), 2);
        assert!(first.binds_runtime() && first.runtime_headers().is_some());
        // Everything is measured: a later root consults no prefix, inventories no unit
        // and gets its own part.
        let later = kept.libraries(of_crypto(), || panic!("measured again"), inventoried_again).unwrap();
        assert_eq!(later, alone);
        assert_eq!(later.libraries().iter().map(|l| l.name).collect::<Vec<_>>(), ["openssl"]);
        assert_eq!(later.libraries()[0].libraries.keys().collect::<Vec<_>>(), ["lib/libcrypto.a"]);
        // A root that only opens files links no library and still binds the runtime's
        // headers. A root with no host operation binds neither.
        let plain = kept.libraries(of_files(), || panic!("measured again"), inventoried_again).unwrap();
        assert_eq!(plain, files);
        assert!(plain.libraries().is_empty() && plain.runtime_headers().is_some());
        assert_ne!(plain.runtime_headers(), later.runtime_headers());
        let none = kept.libraries(HostNeeds::default(), || panic!("measured again"), inventoried_again).unwrap();
        assert!(none.libraries().is_empty() && none.runtime_headers().is_none());
        // The other order gives the same identities.
        let mut kept = KeptHostLibraries::default();
        assert_eq!(kept.libraries(of_files(), || prefixes.clone(), inventory(of_files())).unwrap(), files);
        assert_eq!(kept.libraries(of_crypto(), || prefixes.clone(), inventory(of_crypto())).unwrap(), alone);
        assert_eq!(kept.libraries(all, || prefixes.clone(), inventory(all)).unwrap(), first);
        std::fs::remove_dir_all(root).unwrap();
    }

    /// A directory the compiler accepts as a static OpenSSL provider of this host. Its lock
    /// is correct and its archives are stand-ins, so no release accepts it.
    #[cfg(any(all(target_os = "macos", target_arch = "aarch64"), all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))))]
    fn provider(name: &str, archive: &str) -> PathBuf {
        let root = std::env::temp_dir().join(format!("kamotsu-unix-provider-{}-{name}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let archive = format!("!<arch>\n{archive}");
        for (path, bytes) in [
            ("include/openssl/ssl.h", "ssl"),
            ("include/openssl/evp.h", "evp"),
            ("lib/libcrypto.a", archive.as_str()),
            ("lib/libssl.a", "!<arch>\nssl"),
            ("provider.lock", ""),
        ] {
            let path = root.join(path);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, bytes).unwrap();
        }
        let lock = makoto_cgen::recipe::unix_provider_inventory(&root).unwrap();
        std::fs::write(root.join("provider.lock"), lock).unwrap();
        root
    }

    #[cfg(any(all(target_os = "macos", target_arch = "aarch64"), all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))))]
    #[test]
    fn a_provider_is_measured_once_and_never_after_approval() {
        let root = provider("kept", "one");
        let with = |libraries: &HostLibraries| libraries.with_unix_provider_at(&root);
        let again = |_: &HostLibraries| -> Result<HostLibraries, Diagnostics> { panic!("measured again") };
        let none = || HostPrefixes { openssl: Vec::new(), blst: Vec::new() };
        let mut kept = KeptHostLibraries::default();
        // A program without TLS, and one that also signs with BLS, measure no provider.
        kept.provide(of_files(), again).unwrap();
        kept.provide(of_tls().with(of_bls()), again).unwrap();
        kept.provide(of_tls(), with).unwrap();
        let tls = kept.libraries(of_tls(), none, inventory(of_tls())).unwrap();
        assert!(tls.unix_provider_lock().is_some());
        // Other bytes in the directory change nothing for this process: what it measured
        // is what it approved, and a build refuses files that differ from it.
        std::fs::write(root.join("lib/libcrypto.a"), "!<arch>\ntwo").unwrap();
        kept.provide(of_crypto(), again).unwrap();
        kept.seal(of_tls());
        kept.provide(of_tls(), again).unwrap();
        assert_eq!(kept.libraries(of_tls(), || panic!("measured again"), inventoried_again).unwrap(), tls);
        // A plan without TLS was approved: no provider follows it.
        let mut kept = KeptHostLibraries::default();
        kept.libraries(of_files(), none, inventory(of_files())).unwrap();
        kept.seal(of_files());
        kept.provide(of_tls(), again).unwrap();
        let refused = kept.libraries(of_tls(), || panic!("measured after approval"), inventoried_again).unwrap_err();
        assert_eq!(refused.iter().map(|d| d.code.as_str()).collect::<Vec<_>>(), [codes::PLAN_NOT_APPROVED]);
        std::fs::remove_dir_all(root).unwrap();
    }

    /// On macOS a checked build links the installed OpenSSL and a release the provider.
    /// Neither measurement stands in for the other, before or after an approval.
    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    #[test]
    fn a_checked_build_and_a_release_never_share_a_measurement() {
        let (installed, prefixes) = prefixes("separate");
        let root = provider("separate", "one");
        let none = || HostPrefixes { openssl: Vec::new(), blst: Vec::new() };
        let measured = || {
            let mut kept = KeptBuilds::default();
            let checked = kept.of(false).libraries(of_tls(), || prefixes.clone(), inventory(of_tls())).unwrap();
            // The installed library is measured. The release finds nothing of it.
            assert!(kept.of(true).measured.restricted(of_tls()).is_none());
            kept.of(true).provide(of_tls(), |libraries| libraries.with_unix_provider_at(&root)).unwrap();
            let release = kept.of(true).libraries(of_tls(), none, inventory(of_tls())).unwrap();
            assert_ne!(checked, release);
            assert!(checked.unix_provider_lock().is_none() && release.unix_provider_lock().is_some());
            assert_eq!(kept.of(false).libraries(of_tls(), none, inventoried_again).unwrap(), checked);
            (kept, checked, release)
        };
        let refused = |kept: &mut KeptBuilds, release: bool| {
            for needs in [of_tls(), of_crypto(), of_files()] {
                let refused = kept.of(release).libraries(needs, || panic!("measured after approval"), inventoried_again).unwrap_err();
                assert_eq!(refused.iter().map(|d| d.code.as_str()).collect::<Vec<_>>(), [codes::PLAN_NOT_APPROVED]);
            }
        };
        let (mut kept, _, release) = measured();
        kept.seal(true, of_tls());
        assert_eq!(kept.of(true).libraries(of_tls(), none, inventoried_again).unwrap(), release);
        refused(&mut kept, false);
        let (mut kept, checked, _) = measured();
        kept.seal(false, of_tls());
        assert_eq!(kept.of(false).libraries(of_tls(), none, inventoried_again).unwrap(), checked);
        refused(&mut kept, true);
        for root in [installed, root] {
            std::fs::remove_dir_all(root).unwrap();
        }
    }

    /// The record and the approval of a release with the provider follow its bytes.
    #[cfg(any(all(target_os = "macos", target_arch = "aarch64"), all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))))]
    #[test]
    fn a_relocked_substitute_is_another_approval() {
        use crate::package::plan::tests::{fake_tools, sample};
        use crate::package::plan::{HostInputs, NativeTools, PlanRecord};
        let (one, two) = (provider("approved", "one"), provider("substitute", "two"));
        let record = |root: &Path| {
            let measured = HostLibraries::none()
                .with_unix_provider_at(root)
                .and_then(|libraries| inventory(of_tls())(&libraries))
                .unwrap()
                .restricted(of_tls())
                .unwrap();
            // No release takes either directory: this compiler names neither lock.
            let refused = measured.provider_release_components().unwrap_err();
            assert!(refused.iter().any(|d| d.message.contains("not one this compiler names for releases")), "{refused:?}");
            let mut native: NativeTools = fake_tools();
            native.bind_host(HostInputs::measured(&measured).unwrap());
            let mut record: PlanRecord = sample();
            record.recipe.as_mut().unwrap().0 = makoto_cgen::recipe::UNIX_CRYPTO_RECIPE_ID.into();
            record.native = Some(native);
            record
        };
        let (approved, substitute) = (record(&one), record(&two));
        assert!(approved.services_recipe() && approved.links_host_libraries());
        assert_eq!(approved.digest(), substitute.digest());
        assert_eq!(approved.approval_digest(), record(&one).approval_digest());
        // `approval::gate` answers K0007 when the two digests differ, and names the file.
        assert_ne!(approved.approval_digest(), substitute.approval_digest());
        let changes: Vec<_> = substitute.changes_since(&approved).into_iter().map(|c| c.input).collect();
        assert_eq!(changes, ["host library openssl lib/libcrypto.a"]);
        for root in [one, two] {
            std::fs::remove_dir_all(root).unwrap();
        }
    }

    #[test]
    fn after_approval_nothing_more_is_measured() {
        let (root, prefixes) = prefixes("sealed");
        let mut kept = KeptHostLibraries::default();
        let approved = kept.libraries(of_crypto(), || prefixes.clone(), inventory(of_crypto())).unwrap();
        kept.seal(of_crypto());
        // What the approved plan bound is still supplied, from the kept measurement, and
        // so is the part of it a program with fewer operations builds against.
        assert_eq!(kept.libraries(of_crypto(), || panic!("measured again"), inventoried_again).unwrap(), approved);
        assert!(kept.libraries(of_files(), || panic!("measured again"), inventoried_again).unwrap().binds_runtime());
        // A build that needs more is refused as an approval failure; no prefix is read.
        let refused = |kept: &mut KeptHostLibraries, needs| {
            let refusal = kept.libraries(needs, || panic!("measured after approval"), inventoried_again).unwrap_err();
            assert_eq!(refusal.iter().map(|d| d.code.as_str()).collect::<Vec<_>>(), [codes::PLAN_NOT_APPROVED]);
            assert!(refusal.iter().any(|d| d.message.contains("the approved plan did not bind")), "{refusal:?}");
        };
        for needs in [of_tls(), of_bls()] {
            refused(&mut kept, needs);
        }
        // The same holds for the runtime's headers. An approved of_tls() plan measured
        // `libcrypto.a`, which a cryptographic program links too, but it inventoried no
        // unit of the crypto runtime: that build is refused, not inventoried now. A plan
        // of a root with no host operation bound nothing, so no host build follows it.
        let mut kept = KeptHostLibraries::default();
        let tls = kept.libraries(of_tls(), || prefixes.clone(), inventory(of_tls())).unwrap();
        assert_eq!(tls.libraries()[0].libraries.keys().collect::<Vec<_>>(), ["lib/libcrypto.a", "lib/libssl.a"]);
        kept.seal(of_tls());
        refused(&mut kept, of_crypto());
        let mut kept = KeptHostLibraries::default();
        kept.seal(HostNeeds::default());
        refused(&mut kept, of_files());
        // One process planned a root with TLS and BLS and then approved a root that only
        // opens files. The approved record bound the plain runtime's headers and no
        // library, so what was measured for the other root is not supplied after it.
        let mut kept = KeptHostLibraries::default();
        let all = of_bls().with(of_tls());
        kept.libraries(all, || prefixes.clone(), inventory(all)).unwrap();
        let plain = kept.libraries(of_files(), || panic!("measured again"), inventoried_again).unwrap();
        kept.seal(of_files());
        assert_eq!(kept.libraries(of_files(), || panic!("measured again"), inventoried_again).unwrap(), plain);
        for needs in [of_tls(), of_crypto(), of_bls(), all] {
            refused(&mut kept, needs);
        }
        // A record without host inputs was approved: no host build follows it, whatever
        // the process measured before.
        let mut kept = KeptHostLibraries::default();
        kept.libraries(all, || prefixes.clone(), inventory(all)).unwrap();
        kept.seal(HostNeeds::default());
        for needs in [of_files(), of_tls(), all] {
            refused(&mut kept, needs);
        }
        assert!(kept.libraries(HostNeeds::default(), || panic!("measured again"), inventoried_again).unwrap().libraries().is_empty());
        // Without approval a missing library is an infrastructure condition, and so is a
        // runtime that cannot be inventoried.
        std::fs::remove_file(root.join("blst/lib/libblst.a")).unwrap();
        let mut kept = KeptHostLibraries::default();
        let missing = kept.libraries(of_bls(), || prefixes.clone(), inventory(of_bls())).unwrap_err();
        assert_eq!(missing.iter().next().unwrap().code, codes::NATIVE_UNAVAILABLE);
        let unreadable = kept.libraries(of_files(), || prefixes.clone(), |_| Err(crate::prove::one(codes::IO, "no compiler".to_owned()))).unwrap_err();
        assert_eq!(unreadable.iter().map(|d| d.code.as_str()).collect::<Vec<_>>(), [codes::NATIVE_UNAVAILABLE, codes::IO]);
        // A failed measurement is not kept: nothing was recorded as measured.
        assert_eq!(kept.measured, HostLibraries::default());
        std::fs::remove_dir_all(root).unwrap();
    }
}

#[cfg(test)]
mod scratch_tests;
