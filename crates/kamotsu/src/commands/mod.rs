//! The `kamotsu` commands of `kotowari/05-toolchain.md` §2 (0.1 column).
//!
//! Every command returns its exit status: [`SUCCESS`] only on success.

pub mod audit;
pub mod build;
pub mod check;
pub mod explain;
pub mod fmt;
pub mod lint;
pub mod new;
pub mod plan;
pub mod prove;
pub mod run;
pub mod test;
pub mod workspace;

use crate::package::{load, Package};
use crate::report::Reporter;
use makoto_base::{Diagnostics, SourceMap};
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
}

impl Ctx<'_> {
    /// Load the package, reporting every diagnostic on failure.
    pub fn load(&self) -> Option<Package> {
        self.report_load(load(&self.root))
    }

    pub(crate) fn report_load(&self, result: Result<Package, crate::LoadError>) -> Option<Package> {
        match result {
            Ok(p) => {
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

    pub fn diags(&self, d: &Diagnostics, map: &SourceMap) {
        self.reporter.diagnostics(d, map);
    }

    pub fn target(&self) -> PathBuf {
        crate::target_dir(&self.root)
    }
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
