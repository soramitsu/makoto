//! The provisioned static OpenSSL of macOS and Linux (`kotowari/05-toolchain.md` §11.6,
//! "Unix static provider"). It is an OpenSSL prefix with a lock. The runtime's own units
//! are compiled against its headers and linked with its archives, as a checked macOS
//! build does with the installed OpenSSL.
//!
//! Two questions are separate here.
//!
//! *Which bytes?* `provider.lock` names the target, the pinned source, the configure
//! options and every file. The compiler regenerates it from its own pins and the
//! directory, and requires the same bytes. Anyone can write a correct lock over any
//! archive, so this says nothing about where the archive came from.
//!
//! *May a release link them?* Only when `unix-providers-qualified.txt`, which is part of
//! this compiler, names the digest of the lock. That list is a record of builds from the
//! pinned source. The compiler checks equality with the record. That the record is true
//! rests on whoever made it and on anyone who repeats the build.

use super::{diagnostic, Target, BUILD, ENV, IO, NO_HOST_RUNTIME};
use crate::host_libraries::headers_digest;
use crate::{HostLibraries, HostLibrary, HostNeeds};
use makoto_base::{digest, from_canonical, to_canonical, Diagnostics, Digest, DigestKind};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

/// Names the provider directory. Nothing is found by search.
const VARIABLE: &str = "MAKOTO_UNIX_CRYPTO";
/// The runtime component an Ofuda lists for the provider.
pub(crate) const ID: &str = "unix-static-crypto/1";
const SCHEMA: &str = "makoto.unix-provider.v1";
const LOCK: &str = "provider.lock";
const ARCHIVES: [&str; 2] = ["libcrypto.a", "libssl.a"];
const TARGETS: [Target; 3] = [Target::Arm64AppleMacos, Target::Arm64LinuxMusl, Target::X86_64LinuxMusl];

/// The one pin of the OpenSSL source, shared with the Windows provider.
const PINS: &str = include_str!("windows/providers.json");
const OPTIONS: &str = include_str!("unix-provider-options.txt");
const QUALIFIED: &str = include_str!("unix-providers-qualified.txt");
const IMPORTS: &str = include_str!("macos-provider-imports.txt");

/// A measured provider, as [`HostLibraries`] carries it beside its headers and archives.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct UnixProvider {
    pub target: Target,
    /// The digest of `provider.lock`, which binds every file of the directory.
    pub lock: Digest,
    /// Whether this compiler names the lock as a provider of releases.
    pub qualified: bool,
}

/// The lines of an embedded list without its comments.
fn lines(text: &str) -> impl Iterator<Item = &str> {
    text.lines().map(str::trim).filter(|line| !line.is_empty() && !line.starts_with('#'))
}

/// The libSystem functions a macOS release with the provider may import besides those of
/// the runtime.
pub(super) fn imports() -> Vec<&'static str> {
    lines(IMPORTS).collect()
}

fn options(target: Target) -> Vec<&'static str> {
    lines(OPTIONS)
        .filter_map(|line| line.split_once(' '))
        .filter(|(scope, _)| *scope == "*" || *scope == target.name())
        .map(|(_, option)| option)
        .collect()
}

/// The version and SHA-256 of the pinned OpenSSL source archive.
fn openssl_pin() -> Option<(&'static str, &'static str)> {
    let block = PINS.split_once("\"openssl\": {")?.1.split_once('}')?.0;
    let field = |name: &str| Some(block.split_once(&format!("\"{name}\": \""))?.1.split_once('"')?.0);
    Some((field("version")?, field("sha256")?))
}

/// The lock of a provider for `target` that holds `files`, by path below its directory.
fn inventory(target: Target, files: &BTreeMap<String, Digest>) -> Result<String, Diagnostics> {
    let error = || diagnostic(ENV, "invalid record of the static OpenSSL provider");
    let (version, sha256) = openssl_pin().ok_or_else(error)?;
    let mut record = from_canonical("{}").map_err(|_| error())?;
    record["schema"] = SCHEMA.into();
    record["target"] = target.name().into();
    record["sources"]["openssl"]["version"] = version.into();
    record["sources"]["openssl"]["sha256"] = sha256.into();
    record["options"] = options(target).into();
    for (path, value) in files {
        record["files"][path.as_str()] = value.to_string().into();
    }
    to_canonical(&record).map_err(|_| error())
}

fn unreadable(root: &Path, path: &str) -> Diagnostics {
    diagnostic(IO, &format!("cannot read {path} of the static OpenSSL provider in {}", root.display()))
}

fn outside(root: &Path, path: &str) -> Diagnostics {
    diagnostic(BUILD, &format!("the static OpenSSL provider in {} holds {path}, which is not one of its files", root.display()))
}

fn lacks(root: &Path, path: &str) -> Diagnostics {
    diagnostic(BUILD, &format!("the static OpenSSL provider in {} lacks {path}", root.display()))
}

/// The entries of `root/directory` by path below `root`, each with whether it is a
/// directory. A link or a special file is not part of a provider.
fn entries(root: &Path, directory: &str) -> Result<BTreeMap<String, bool>, Diagnostics> {
    let mut found = BTreeMap::new();
    for entry in fs::read_dir(root.join(directory)).map_err(|_| unreadable(root, directory))? {
        let entry = entry.map_err(|_| unreadable(root, directory))?;
        let path = format!("{directory}/{}", entry.file_name().to_string_lossy());
        let kind = entry.file_type().map_err(|_| unreadable(root, &path))?;
        if !kind.is_dir() && !kind.is_file() {
            return Err(outside(root, &path));
        }
        found.insert(path, kind.is_dir());
    }
    Ok(found)
}

/// Require exactly `expected`, paths below `root`, in `root/directory`.
fn holds(root: &Path, directory: &str, expected: &[(&str, bool)]) -> Result<(), Diagnostics> {
    let found = entries(root, directory)?;
    if let Some((path, _)) = found.iter().find(|(path, is_directory)| !expected.contains(&(path.as_str(), **is_directory))) {
        return Err(outside(root, path));
    }
    match expected.iter().find(|(path, _)| !found.contains_key(*path)) {
        Some((path, _)) => Err(lacks(root, path)),
        None => Ok(()),
    }
}

/// Every file of the provider but its lock, by path, with its digest.
fn files(root: &Path) -> Result<BTreeMap<String, Digest>, Diagnostics> {
    holds(root, ".", &[("./include", true), ("./lib", true), ("./provider.lock", false)])?;
    holds(root, "include", &[("include/openssl", true)])?;
    holds(root, "lib", &[("lib/libcrypto.a", false), ("lib/libssl.a", false)])?;
    let mut files = BTreeMap::new();
    for (path, is_directory) in entries(root, "include/openssl")? {
        let name = path.strip_prefix("include/openssl/").unwrap_or(&path);
        let plain = name.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.' | b'-'));
        if is_directory || !plain || name.starts_with('.') || !name.ends_with(".h") {
            return Err(outside(root, &path));
        }
        let bytes = fs::read(root.join(&path)).map_err(|_| unreadable(root, &path))?;
        files.insert(path, digest(DigestKind::Tool, &bytes));
    }
    for name in ARCHIVES {
        let path = format!("lib/{name}");
        let bytes = fs::read(root.join(&path)).map_err(|_| unreadable(root, &path))?;
        if !bytes.starts_with(b"!<arch>\n") {
            return Err(diagnostic(BUILD, &format!("{path} of the static OpenSSL provider in {} is not a static archive", root.display())));
        }
        files.insert(path, digest(DigestKind::Tool, &bytes));
    }
    for required in ["include/openssl/evp.h", "include/openssl/ssl.h"] {
        if !files.contains_key(required) {
            return Err(lacks(root, required));
        }
    }
    Ok(files)
}

/// The native target when it is one of this provider.
fn native() -> Option<Target> {
    Target::native().filter(|target| TARGETS.contains(target))
}

fn absent() -> Diagnostics {
    let host = native().map_or("this host", Target::name);
    diagnostic(
        NO_HOST_RUNTIME,
        &format!("TLS and cryptography need a static OpenSSL here: set {VARIABLE} to the absolute path of a provider provisioned for {host}"),
    )
}

/// Measure the provider the environment names, for the native target.
pub(crate) fn measure() -> Result<(HostLibrary, UnixProvider), Diagnostics> {
    let root = std::env::var_os(VARIABLE).map(PathBuf::from).filter(|path| path.is_absolute()).ok_or_else(absent)?;
    measure_native(&root)
}

/// As [`measure`], for the directory `root`.
pub(crate) fn measure_native(root: &Path) -> Result<(HostLibrary, UnixProvider), Diagnostics> {
    let target = native().ok_or_else(absent)?;
    measure_at(&fs::canonicalize(root).map_err(|_| absent())?, target, QUALIFIED)
}

pub(super) fn measure_at(root: &Path, target: Target, qualified: &str) -> Result<(HostLibrary, UnixProvider), Diagnostics> {
    let files = files(root)?;
    let presented = fs::read(root.join(LOCK)).map_err(|_| unreadable(root, LOCK))?;
    if presented != inventory(target, &files)?.as_bytes() {
        for other in TARGETS.into_iter().filter(|other| *other != target) {
            if presented == inventory(other, &files)?.as_bytes() {
                return Err(diagnostic(
                    NO_HOST_RUNTIME,
                    &format!("the static OpenSSL provider in {} is for {}, not for {}", root.display(), other.name(), target.name()),
                ));
            }
        }
        return Err(diagnostic(
            BUILD,
            &format!("{LOCK} in {} differs from the target, the pinned OpenSSL source, the configure options or the files beside it", root.display()),
        ));
    }
    let lock = digest(DigestKind::Tool, &presented);
    let named = format!("{} {lock}", target.name());
    let qualified = lines(qualified).any(|line| line == named);
    let (libraries, header_files): (BTreeMap<_, _>, BTreeMap<_, _>) = files.into_iter().partition(|(path, _)| path.starts_with("lib/"));
    let library = HostLibrary { name: "openssl", location: root.to_path_buf(), headers: headers_digest(&header_files), header_files, libraries };
    Ok((library, UnixProvider { target, lock, qualified }))
}

/// The lock that the provider directory `root` must hold for the native target.
/// `scripts/unix-crypto/build.py` writes the same text. A lock written with this function
/// binds bytes. It qualifies nothing.
#[doc(hidden)]
pub fn unix_provider_inventory(root: &Path) -> Result<String, Diagnostics> {
    inventory(native().ok_or_else(absent)?, &files(root)?)
}

/// What extends the recipe of `target` for `libraries`: nothing but the embedded runtime
/// (`None`), or the measured provider. Everything else is refused with `refusal`: another
/// OpenSSL, blst, more than the provider supplies, or a provider for another target. A
/// `release` links a provider only when this compiler names it.
pub(crate) fn admitted<'a>(
    libraries: &'a HostLibraries,
    target: Target,
    release: bool,
    refusal: &str,
) -> Result<Option<&'a UnixProvider>, Diagnostics> {
    let refused = || diagnostic(BUILD, refusal);
    let Some(provider) = libraries.unix_provider() else {
        let embedded = libraries.needs() == HostNeeds::thread() && libraries.libraries().is_empty();
        return if embedded { Ok(None) } else { Err(refused()) };
    };
    let [library] = libraries.libraries() else { return Err(refused()) };
    if library.name != "openssl" || provider.target != target || !libraries.needs().within_unix_provider() {
        return Err(refused());
    }
    if release && !provider.qualified {
        return Err(diagnostic(
            BUILD,
            &format!(
                "the static OpenSSL provider in {} is not one this compiler names for releases (lock {}); its lock binds its bytes and does not show that they were built from the pinned source",
                library.location.display(),
                provider.lock
            ),
        ));
    }
    Ok(Some(provider))
}

#[cfg(test)]
pub(super) mod tests;
