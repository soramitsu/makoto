//! The `kamotsu` commands of `kotowari/05-toolchain.md` §2 (0.1 column).
//!
//! Every command returns its exit status: [`SUCCESS`] only on success.

pub mod audit;
pub mod build;
pub mod check;
pub mod explain;
pub mod fmt;
pub mod interp;
pub mod learn;
pub mod lint;
pub mod new;
pub(crate) mod performance;
pub mod plan;
pub mod prove;
pub mod run;
pub mod test;
pub mod workspace;

use crate::approval::{Operation, Request};
use crate::codes;
use crate::package::{load, Package, Stopped};
use crate::report::Reporter;
use makoto_base::{Diagnostic, Diagnostics, SourceMap, Span};
use std::path::{Path, PathBuf};

/// Success.
pub const SUCCESS: i32 = 0;
/// The command ran and its answer is negative: a check failed, a release or a certificate
/// was refused, a test failed, an obligation is open.
pub const FAILURE: i32 = 1;
/// The command line was invalid.
pub const USAGE: i32 = 2;
/// Infrastructure: a required tool is unavailable or a result was inconclusive. Never a
/// verdict on the program.
pub const INFRASTRUCTURE: i32 = 3;
/// `kamotsu verify` only: *source-proof replay passed* — steps 1–6 passed but the native tool
/// environment is unavailable, so the native checks are pending. Never an acceptance.
pub const SOURCE_PROOF_REPLAY_PASSED: i32 = 4;

/// What every command needs.
pub struct Ctx<'a> {
    /// The package directory.
    pub root: PathBuf,
    pub reporter: &'a Reporter,
    /// Local replacements and the approved plan given on the command line. Only the
    /// commands that build a root's plan consult it ([`Ctx::load_for`]); others ignore it.
    pub request: Request,
}

impl<'a> Ctx<'a> {
    /// A context with no replacement and no plan approval.
    pub fn new(root: PathBuf, reporter: &'a Reporter) -> Self {
        Self { root, reporter, request: Request::default() }
    }
}

impl Ctx<'_> {
    /// Load the package, reporting every diagnostic on failure.
    pub fn load(&self) -> Option<Package> {
        self.report_load(load(&self.root))
    }

    pub(crate) fn report_load(&self, result: Result<Package, crate::LoadError>) -> Option<Package> {
        match result {
            Ok(p) => {
                if let Err(d) = crate::review::pin(self, &p) {
                    self.reporter.diagnostic(&d, &p.map);
                    return None;
                }
                self.reporter.status(
                    "Makotoc",
                    format!(
                        "front end checked {} {} ({} source files; Core {})",
                        p.manifest.name,
                        p.manifest.version,
                        p.inventory.files.len(),
                        p.program().digest().map(|d| d.to_string()).unwrap_or_default()
                    ),
                );
                Some(p)
            }
            Err(e) => {
                self.reporter.diagnostics(&e.diagnostics, &e.map);
                self.reporter.status("Makotoc", "the package did not pass the checks");
                None
            }
        }
    }

    /// Load the root for `op` with the requested replacements and plan approval. The plan
    /// gate runs on the discovered graph before the compiler consumes it, so a refusal
    /// happens before any generator replay, proof search, replay or native compile.
    pub(crate) fn load_for(&self, op: Operation) -> Option<Package> {
        let mut reached = false;
        let result = crate::package::load_planned(&self.root, &self.request.replace, |graph| {
            reached = true;
            match &self.request.expect {
                Some(_) => crate::approval::gate(self, op, &crate::package::plan::PlanInputs::from_graph(graph)).map(drop),
                None => Ok(()),
            }
        });
        self.report_planned(result, reached)
    }

    /// Report a planned load. A plan that stopped before the gate is incomplete and can
    /// never satisfy `--expect-plan`.
    pub(crate) fn report_planned(&self, result: Result<Package, Stopped>, gated: bool) -> Option<Package> {
        match result {
            Ok(pkg) => self.report_load(Ok(pkg)),
            Err(Stopped::Refused) => None,
            Err(Stopped::Load(error)) => {
                self.report_load(Err(error));
                if self.request.expect.is_some() && !gated {
                    self.reporter.diagnostic(
                        &Diagnostic::error(
                            codes::PLAN_NOT_APPROVED,
                            Span::DUMMY,
                            "the plan of this root is incomplete, so it cannot satisfy --expect-plan; nothing was built",
                        ),
                        &SourceMap::new(),
                    );
                }
                None
            }
        }
    }

    pub fn diags(&self, d: &Diagnostics, map: &SourceMap) {
        self.reporter.diagnostics(d, map);
    }

    pub fn target(&self) -> PathBuf {
        crate::target_dir(&self.root)
    }
}

/// [0.2] Refuse a root whose manifest is a `0.2.0` package asking for a 0.1 proof profile
/// (`O0920`, ch. 05 §11.1, ch. 09 §4) before any build step, so that nothing is written under
/// `target/`. Returns the exit status when the root is refused. Every other manifest error is
/// left to the ordinary load, which reports it with the rest.
pub fn refuse_profile_01(ctx: &Ctx) -> Option<i32> {
    let path = ctx.root.join("Kamotsu.toml");
    let text = std::fs::read_to_string(&path).ok()?;
    if !ofuda::language_of(&text).is_02() {
        return None;
    }
    let mut map = SourceMap::new();
    let file = map.add("Kamotsu.toml", text.clone());
    let diagnostics = ofuda::parse_manifest(&text, file).err()?;
    let mut refused = Diagnostics::new();
    for d in diagnostics.iter().filter(|d| d.code == ofuda::codes::PROFILE_01_REQUESTED) {
        refused.push(d.clone());
    }
    if refused.is_empty() {
        return None;
    }
    ctx.diags(&refused, &map);
    Some(FAILURE)
}

/// Exit status for a set of diagnostics that stopped a command: infrastructure codes
/// (`K01xx`, Saniwa's toolchain codes, the native environment) give [`INFRASTRUCTURE`].
pub fn exit_for(d: &Diagnostics) -> i32 {
    let infra = d.iter().any(|x| {
        matches!(x.code.as_str(), "K0101" | "K0102" | "K0205" | "W0001" | "W0002" | "W0005" | "W0008" | "W0011" | "C0710")
    });
    if infra {
        INFRASTRUCTURE
    } else {
        FAILURE
    }
}

/// Write `bytes` to `path` atomically (a temporary sibling, then a rename).
pub fn write_atomic(path: &Path, bytes: &[u8]) -> std::io::Result<()> {
    let name = path.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default();
    let tmp = path.with_file_name(format!(".{name}.tmp{}", std::process::id()));
    std::fs::write(&tmp, bytes)?;
    std::fs::rename(&tmp, path).inspect_err(|_| {
        let _ = std::fs::remove_file(&tmp);
    })
}
