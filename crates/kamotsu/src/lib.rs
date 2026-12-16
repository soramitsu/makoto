//! Kamotsu: the Makoto build tool, and the pipeline library that `kamotsu`, `makotoc` and the
//! end-to-end tests share (`kotowari/05-toolchain.md`).
//!
//! ```text
//! package dir ──scan──▶ snapshot ──front end (on the snapshot's bytes)──▶ Core + facts
//!   ──Ukehi──▶ obligations, Defs/Goals, digests ──Saniwa──▶ base, replay
//!   ──proof producer──▶ evidence ──replay──▶ proof-admitted Core
//!   ──back end──▶ C, executable ──optional release──▶ certificate, evidence bundle, policy
//! ```
//!
//! Ordinary compilation, releases and independent verification share the source proof
//! requirement. Only proof-admitted inputs can reach the package back end.
//!
//! | Module | Contents |
//! | --- | --- |
//! | [`identity`] | toolchain identity (version, build digest, kernel, prelude, proof library) |
//! | [`package`] | snapshot, manifest, policy file, front end, inventory, interface digests |
//! | [`compiler`] | proof admission before emission and execution |
//! | [`prove`] | obligations, replay base, evidence production and replay |
//! | [`certify`] | assembling and checking an Ofuda |
//! | [`native`] | C generation and the recipe build; native test harnesses |
//! | [`release`] | `build --release` with staging and atomic publication |
//! | [`verify`] | `kamotsu verify`, the eight steps of ch. 05 §6.3 |
//! | [`commands`] | the other commands |
//! | [`report`] | human and JSON output |
//! | [`codes`] | `K` diagnostic codes |

pub mod approval;
pub mod bounds;
pub mod certify;
pub mod codes;
pub mod commands;
pub mod compat;
pub mod compiler;
pub mod generator;
pub mod history;
pub mod identity;
pub mod native;
pub mod native_proof;
pub mod package;
pub mod proof_profile;
pub mod prove;
pub mod release;
pub mod report;
pub mod review;
pub mod sources;
pub mod verify;
#[cfg(windows)]
pub(crate) use makoto_base::windows_fs;
#[cfg(windows)]
mod windows_host;
pub(crate) mod witness_cache;

pub use package::{load, LoadError, Package};
pub use report::{Format, Reporter};

/// The directory under a package where Kamotsu keeps build state and outputs:
///
/// ```text
/// target/
///   debug/<name>                 checked build (`kamotsu build`)
///   release -> releases/<id>     the published release (a symbolic link, swapped atomically)
///   releases/<id>/<name>         release executable or canonical library Core
///   releases/<id>/<name>.ofuda   its Ofuda
///   releases/<id>/<name>.evidence/   its evidence bundle
///   kamotsu/base/                Saniwa replay bases (removed after each command)
///   kamotsu/evidence/            advisory evidence cache (never an input to a verdict)
///   kamotsu/staging/             release staging (removed after each command)
///   kamotsu/native/              native builds of `kamotsu test --native`
/// ```
pub fn target_dir(root: &std::path::Path) -> std::path::PathBuf {
    root.join("target")
}
