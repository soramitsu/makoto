//! The installed libraries of a checked host build: which of them a program needs, the
//! measured content of each, and the private copies a build compiles and links against.
//!
//! A library is identified by content alone: the digest of every header a build may read
//! and of every archive it links. The directory that supplied the files is kept for
//! display and never enters an identity, so the same bytes under two prefixes are one
//! library and different bytes under one prefix are two.
//!
//! A build never passes an installed prefix to the compiler or linker. It copies the
//! measured files into its stage, checks each copy against the measurement, and uses
//! only the copies. A file that changed after it was measured stops the build.

use crate::recipe::{diagnostic, BUILD, IO};
use makoto_base::{digest, Diagnostic, Diagnostics, Digest, DigestKind, Span};
use makoto_core::{HostOp, Intrinsic, Program};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

/// Names the blst prefix. Without it the fixed candidates of [`HostPrefixes`] are tried.
pub const BLST_PREFIX: &str = "MAKOTO_BLST_PREFIX";
const OPENSSL_ROOT: &str = "/opt/homebrew/opt/openssl@3";

/// The installed libraries the host operations of a program require.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct HostNeeds {
    /// A TLS operation: the host runtime is compiled against OpenSSL and links `libssl`.
    pub tls: bool,
    /// A cryptographic operation: the crypto runtime is compiled and `libcrypto` linked.
    pub crypto: bool,
    /// BLS signing: the crypto runtime is compiled against blst and links its archive.
    pub bls: bool,
}

impl HostNeeds {
    /// What one host operation requires. The checked host build and the plan of a
    /// command both decide from this function.
    pub fn of(op: HostOp) -> Self {
        Self {
            tls: matches!(op, HostOp::TlsConnect | HostOp::TlsVerified | HostOp::TlsPeerDer),
            crypto: op.is_crypto(),
            bls: op == HostOp::BlsSign,
        }
    }

    /// What the host operations declared in `program` require.
    pub fn of_program(program: &Program) -> Self {
        program
            .fns
            .iter()
            .filter_map(|f| match f.intrinsic {
                Some(Intrinsic::Host(op)) => Some(Self::of(op)),
                _ => None,
            })
            .fold(Self::default(), Self::with)
    }

    pub fn with(self, other: Self) -> Self {
        Self { tls: self.tls || other.tls, crypto: self.crypto || other.crypto, bls: self.bls || other.bls }
    }

    pub fn is_empty(self) -> bool {
        self == Self::default()
    }

    /// Whether every library `other` requires is required here too.
    pub fn covers(self, other: Self) -> bool {
        self.with(other) == self
    }
}

/// Where each library is looked for, first match first.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HostPrefixes {
    pub openssl: Vec<PathBuf>,
    pub blst: Vec<PathBuf>,
}

impl HostPrefixes {
    /// OpenSSL has one fixed location. blst is taken from `MAKOTO_BLST_PREFIX` alone when
    /// the variable is set, else from the first of the fixed candidates that holds it.
    pub fn from_environment() -> Self {
        let blst = match std::env::var_os(BLST_PREFIX) {
            Some(path) => vec![PathBuf::from(path)],
            None => vec![
                #[cfg(not(feature = "installed-layout"))]
                PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../target/host-libs/blst"),
                PathBuf::from("/opt/homebrew/opt/blst"),
                PathBuf::from("/usr/local"),
            ],
        };
        Self { openssl: vec![PathBuf::from(OPENSSL_ROOT)], blst }
    }
}

/// One measured library.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HostLibrary {
    pub name: &'static str,
    /// The canonical directory that supplied the files. For display; not an identity.
    pub location: PathBuf,
    /// Digest of the sorted `(path, content digest)` list of [`Self::header_files`].
    pub headers: Digest,
    /// Each header a build may read, by its path below the prefix.
    pub header_files: BTreeMap<String, Digest>,
    /// Each archive a build links, by its path below the prefix.
    pub libraries: BTreeMap<String, Digest>,
}

/// The measured libraries of one set of needs.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct HostLibraries {
    needs: HostNeeds,
    libraries: Vec<HostLibrary>,
}

fn unavailable(message: String) -> Diagnostics {
    diagnostic(BUILD, &message)
}

fn file_digest(path: &Path) -> Option<Digest> {
    fs::read(path).ok().map(|bytes| digest(DigestKind::Tool, &bytes))
}

/// Path components that cannot be confused in the header inventory or escape a stage.
fn plain(name: &str) -> bool {
    !name.is_empty() && !name.starts_with('.') && name.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-'))
}

fn headers_digest(files: &BTreeMap<String, Digest>) -> Digest {
    let mut inventory = String::from("makoto.host-library.headers.v1\n");
    for (path, digest) in files {
        inventory.push_str(&format!("{path} {digest}\n"));
    }
    digest(DigestKind::Tool, inventory.as_bytes())
}

/// Every file below `prefix/directory`, by its path below `prefix`.
fn header_tree(prefix: &Path, directory: &str, files: &mut BTreeMap<String, Digest>) -> Result<(), String> {
    let entries = fs::read_dir(prefix.join(directory)).map_err(|e| format!("cannot list {directory}: {e}"))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("cannot list {directory}: {e}"))?;
        let name = entry.file_name();
        let relative = match name.to_str() {
            Some(name) if plain(name) => format!("{directory}/{name}"),
            _ => return Err(format!("{directory} holds an entry with an unexpected name ({})", name.to_string_lossy().escape_default())),
        };
        let kind = fs::metadata(entry.path()).map_err(|e| format!("cannot inspect {relative}: {e}"))?;
        if kind.is_dir() {
            header_tree(prefix, &relative, files)?;
        } else if kind.is_file() {
            let digest = file_digest(&entry.path()).ok_or_else(|| format!("cannot read {relative}"))?;
            files.insert(relative, digest);
        } else {
            return Err(format!("{relative} is neither a file nor a directory"));
        }
    }
    Ok(())
}

struct Layout {
    name: &'static str,
    /// Files whose presence selects a prefix.
    required: &'static [&'static str],
    /// A directory of headers, measured whole.
    header_tree: Option<&'static str>,
    headers: &'static [&'static str],
}

const OPENSSL: Layout = Layout {
    name: "openssl",
    required: &["include/openssl/ssl.h", "include/openssl/evp.h", "lib/libcrypto.a"],
    header_tree: Some("include/openssl"),
    headers: &[],
};
const BLST: Layout = Layout {
    name: "blst",
    required: &["include/blst.h", "include/blst_aux.h", "lib/libblst.a"],
    header_tree: None,
    headers: &["include/blst.h", "include/blst_aux.h"],
};

/// The archives of library `name` that a build with `needs` links. Empty when the build
/// does not use the library at all.
fn archives(name: &str, needs: HostNeeds) -> &'static [&'static str] {
    match name {
        "openssl" if needs.tls => &["lib/libcrypto.a", "lib/libssl.a"],
        "openssl" if needs.crypto => &["lib/libcrypto.a"],
        "blst" if needs.bls => &["lib/libblst.a"],
        _ => &[],
    }
}

impl Layout {
    /// The first candidate holding the library, with its headers measured.
    fn locate(&self, candidates: &[PathBuf]) -> Result<HostLibrary, Diagnostics> {
        let found = candidates.iter().find(|p| self.required.iter().all(|file| p.join(file).is_file()));
        let Some(prefix) = found else {
            let searched: Vec<_> = candidates.iter().map(|p| p.display().to_string()).collect();
            let mut error = Diagnostic::error(BUILD, Span::DUMMY, format!(
                "the checked host build needs the {} headers and static archive ({}), found in none of: {}",
                self.name,
                self.required.join(", "),
                searched.join(", ")
            ));
            if self.name == BLST.name {
                error = error.with_note(format!("{BLST_PREFIX} names the blst prefix"));
            }
            let mut errors = Diagnostics::new();
            errors.push(error);
            return Err(errors);
        };
        let location = prefix.canonicalize().map_err(|e| unavailable(format!("cannot locate {}: {e}", prefix.display())))?;
        let failed = |reason: String| unavailable(format!("cannot measure the {} library in {}: {reason}", self.name, location.display()));
        let mut header_files = BTreeMap::new();
        if let Some(directory) = self.header_tree {
            header_tree(&location, directory, &mut header_files).map_err(failed)?;
        }
        for &header in self.headers {
            let digest = file_digest(&location.join(header)).ok_or_else(|| failed(format!("cannot read {header}")))?;
            header_files.insert(header.to_owned(), digest);
        }
        Ok(HostLibrary { name: self.name, headers: headers_digest(&header_files), header_files, libraries: BTreeMap::new(), location })
    }
}

impl HostLibrary {
    /// Measure one more archive of this library.
    fn link(&mut self, archive: &str) -> Result<(), Diagnostics> {
        if !self.libraries.contains_key(archive) {
            let digest = file_digest(&self.location.join(archive)).ok_or_else(|| {
                unavailable(format!("the checked host build needs {archive} of the {} library in {}, and it cannot be read", self.name, self.location.display()))
            })?;
            self.libraries.insert(archive.to_owned(), digest);
        }
        Ok(())
    }
}

impl HostLibraries {
    /// The measurement that covers no library: a program without these operations.
    pub fn none() -> Self {
        Self::default()
    }

    pub fn needs(&self) -> HostNeeds {
        self.needs
    }

    /// The measured libraries, sorted by name.
    pub fn libraries(&self) -> &[HostLibrary] {
        &self.libraries
    }

    /// This measurement extended to cover `needs`. What is already measured is kept and
    /// never measured again; only the missing headers and archives are read.
    pub fn extended(&self, needs: HostNeeds, prefixes: &HostPrefixes) -> Result<Self, Diagnostics> {
        let needs = self.needs.with(needs);
        let mut libraries: BTreeMap<&str, HostLibrary> = self.libraries.iter().map(|l| (l.name, l.clone())).collect();
        for (layout, candidates) in [(&OPENSSL, &prefixes.openssl), (&BLST, &prefixes.blst)] {
            let archives = archives(layout.name, needs);
            if archives.is_empty() {
                continue;
            }
            let mut entry = match libraries.remove(layout.name) {
                Some(measured) => measured,
                None => layout.locate(candidates)?,
            };
            for archive in archives {
                entry.link(archive)?;
            }
            libraries.insert(layout.name, entry);
        }
        Ok(Self { needs, libraries: libraries.into_values().collect() })
    }

    /// The part of this measurement a build with `needs` uses: the libraries it reads and
    /// the archives it links, and nothing else that was measured. `None` when `needs`
    /// asks for something that was not measured.
    ///
    /// A process keeps one growing measurement and may plan several roots. Each root's
    /// identity is the restriction to its own needs, so it does not depend on which
    /// other roots the process measured first.
    pub fn restricted(&self, needs: HostNeeds) -> Option<Self> {
        if !self.needs.covers(needs) {
            return None;
        }
        let libraries = self
            .libraries
            .iter()
            .filter_map(|library| {
                let archives = archives(library.name, needs);
                (!archives.is_empty()).then(|| {
                    let mut library = library.clone();
                    library.libraries.retain(|path, _| archives.contains(&path.as_str()));
                    library
                })
            })
            .collect();
        Some(Self { needs, libraries })
    }

    /// Measure the libraries `needs` requires.
    pub fn measure(needs: HostNeeds, prefixes: &HostPrefixes) -> Result<Self, Diagnostics> {
        Self::none().extended(needs, prefixes)
    }

    /// Copy what a build with `needs` reads and links into `stage/host-libs/<name>`,
    /// refusing any file whose bytes are not the measured ones. Returns each staged
    /// library's directory relative to `stage`, by name.
    pub(crate) fn stage(&self, needs: HostNeeds, stage: &Path) -> Result<BTreeMap<&'static str, PathBuf>, Diagnostics> {
        if !self.needs.covers(needs) {
            return Err(diagnostic(BUILD, "the checked host build needs a host library that was not measured for this command"));
        }
        let mut staged = BTreeMap::new();
        for library in &self.libraries {
            let archives = archives(library.name, needs);
            if archives.is_empty() {
                continue;
            }
            let relative = Path::new("host-libs").join(library.name);
            let files = library.header_files.iter().map(|(path, digest)| (path.as_str(), digest)).chain(archives.iter().map(|&path| {
                (path, library.libraries.get(path).expect("an archive of covered needs is measured"))
            }));
            for (path, expected) in files {
                let bytes = fs::read(library.location.join(path)).map_err(|_| {
                    diagnostic(BUILD, &format!("{path} of the {} library is no longer readable in {}", library.name, library.location.display()))
                })?;
                if digest(DigestKind::Tool, &bytes) != *expected {
                    return Err(diagnostic(
                        BUILD,
                        &format!("{path} of the {} library in {} changed after it was measured", library.name, library.location.display()),
                    ));
                }
                let copy = stage.join(&relative).join(path);
                fs::create_dir_all(copy.parent().expect("a staged file has a directory"))
                    .and_then(|()| fs::write(&copy, bytes))
                    .map_err(|_| diagnostic(IO, "could not stage a host library"))?;
            }
            staged.insert(library.name, relative);
        }
        Ok(staged)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn scratch(name: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("makoto-host-libraries-{}-{name}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    fn write(root: &Path, path: &str, bytes: &[u8]) {
        let path = root.join(path);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, bytes).unwrap();
    }

    fn blst(root: &Path, archive: &[u8]) -> PathBuf {
        write(root, "include/blst.h", b"#include \"blst_aux.h\"\n");
        write(root, "include/blst_aux.h", b"/* aux */\n");
        write(root, "lib/libblst.a", archive);
        root.to_owned()
    }

    fn openssl(root: &Path, crypto: &[u8]) -> PathBuf {
        for header in ["ssl.h", "evp.h", "err.h"] {
            write(root, &format!("include/openssl/{header}"), header.as_bytes());
        }
        write(root, "lib/libcrypto.a", crypto);
        write(root, "lib/libssl.a", b"ssl archive");
        root.to_owned()
    }

    const BLS: HostNeeds = HostNeeds { tls: false, crypto: true, bls: true };
    const TLS: HostNeeds = HostNeeds { tls: true, crypto: false, bls: false };

    fn identity(libraries: &HostLibraries) -> Vec<(&str, Digest, BTreeMap<String, Digest>)> {
        libraries.libraries().iter().map(|l| (l.name, l.headers, l.libraries.clone())).collect()
    }

    #[test]
    fn needs_follow_the_host_operations() {
        assert!(HostNeeds::of(HostOp::Read).is_empty() && HostNeeds::of(HostOp::Random).is_empty());
        assert_eq!(HostNeeds::of(HostOp::TlsPeerDer), TLS);
        assert_eq!(HostNeeds::of(HostOp::ChachaSeal), HostNeeds { crypto: true, ..HostNeeds::default() });
        assert_eq!(HostNeeds::of(HostOp::BlsSign), BLS);
        assert!(BLS.with(TLS).covers(TLS) && !BLS.covers(TLS) && TLS.covers(HostNeeds::default()));
    }

    #[test]
    fn identity_is_the_content_and_never_the_prefix() {
        let t = scratch("identity");
        let ssl = openssl(&t.join("ssl"), b"crypto archive");
        let prefixes = |blst: &Path| HostPrefixes { openssl: vec![ssl.clone()], blst: vec![t.join("absent"), blst.to_owned()] };
        let a = HostLibraries::measure(BLS, &prefixes(&blst(&t.join("a"), b"archive one"))).unwrap();
        let same = HostLibraries::measure(BLS, &prefixes(&blst(&t.join("b"), b"archive one"))).unwrap();
        let other = HostLibraries::measure(BLS, &prefixes(&blst(&t.join("c"), b"archive two"))).unwrap();
        // The same bytes under another prefix are the same library.
        assert_ne!(a.libraries()[0].location, same.libraries()[0].location);
        assert_eq!(identity(&a), identity(&same));
        // Another archive is another library, and only the archive digest differs.
        assert_ne!(identity(&a), identity(&other));
        assert_eq!(a.libraries()[0].headers, other.libraries()[0].headers);
        assert_ne!(a.libraries()[0].libraries["lib/libblst.a"], other.libraries()[0].libraries["lib/libblst.a"]);
        assert_eq!(a.libraries().iter().map(|l| l.name).collect::<Vec<_>>(), ["blst", "openssl"]);
        // A crypto-only program links libcrypto alone; TLS adds libssl.
        assert_eq!(a.libraries()[1].libraries.keys().collect::<Vec<_>>(), ["lib/libcrypto.a"]);
        let tls = HostLibraries::measure(TLS, &prefixes(&t.join("a"))).unwrap();
        assert_eq!(tls.libraries().len(), 1);
        assert_eq!(tls.libraries()[0].libraries.keys().collect::<Vec<_>>(), ["lib/libcrypto.a", "lib/libssl.a"]);
        // A changed or added header changes the header identity.
        let headers = a.libraries()[1].headers;
        write(&ssl, "include/openssl/extra.h", b"extra");
        assert_ne!(HostLibraries::measure(BLS, &prefixes(&t.join("a"))).unwrap().libraries()[1].headers, headers);
        fs::remove_dir_all(t).unwrap();
    }

    #[test]
    fn a_missing_library_is_an_error_and_never_an_empty_measurement() {
        let t = scratch("missing");
        let ssl = openssl(&t.join("ssl"), b"crypto archive");
        let prefixes = HostPrefixes { openssl: vec![ssl.clone()], blst: vec![t.join("absent")] };
        let error = HostLibraries::measure(BLS, &prefixes).unwrap_err();
        assert!(error.iter().any(|d| d.message.contains("needs the blst headers and static archive") && d.message.contains("absent")), "{error:?}");
        // A prefix without the archive does not supply the library.
        blst(&t.join("absent"), b"archive");
        fs::remove_file(t.join("absent/lib/libblst.a")).unwrap();
        assert!(HostLibraries::measure(BLS, &prefixes).is_err());
        // TLS needs libssl of the located OpenSSL.
        fs::remove_file(ssl.join("lib/libssl.a")).unwrap();
        let error = HostLibraries::measure(TLS, &prefixes).unwrap_err();
        assert!(error.iter().any(|d| d.message.contains("lib/libssl.a")), "{error:?}");
        assert!(HostLibraries::measure(HostNeeds::default(), &prefixes).unwrap().libraries().is_empty());
        fs::remove_dir_all(t).unwrap();
    }

    #[test]
    fn an_extension_keeps_what_was_measured() {
        let t = scratch("extended");
        let ssl = openssl(&t.join("ssl"), b"crypto archive");
        let prefixes = HostPrefixes { openssl: vec![ssl.clone()], blst: vec![blst(&t.join("blst"), b"archive")] };
        let crypto = HostLibraries::measure(HostNeeds { crypto: true, ..HostNeeds::default() }, &prefixes).unwrap();
        // The archive changes on disk; the kept measurement does not follow it.
        write(&ssl, "lib/libcrypto.a", b"another archive");
        let all = crypto.extended(BLS.with(TLS), &prefixes).unwrap();
        assert_eq!(all.needs(), BLS.with(TLS));
        let measured = &all.libraries()[1];
        assert_eq!(measured.libraries["lib/libcrypto.a"], crypto.libraries()[0].libraries["lib/libcrypto.a"]);
        assert_eq!(measured.libraries.len(), 2);
        assert_eq!(crypto.extended(HostNeeds::default(), &prefixes).unwrap(), crypto);
        fs::remove_dir_all(t).unwrap();
    }

    #[test]
    fn a_restriction_is_what_its_needs_alone_would_measure() {
        let t = scratch("restricted");
        let prefixes = HostPrefixes { openssl: vec![openssl(&t.join("ssl"), b"crypto archive")], blst: vec![blst(&t.join("blst"), b"archive")] };
        let crypto = HostNeeds { crypto: true, ..HostNeeds::default() };
        let all = HostLibraries::measure(BLS.with(TLS), &prefixes).unwrap();
        // Whatever else a process measured first, each set of needs has one identity.
        for needs in [HostNeeds::default(), crypto, TLS, BLS, BLS.with(TLS)] {
            assert_eq!(all.restricted(needs).unwrap(), HostLibraries::measure(needs, &prefixes).unwrap(), "{needs:?}");
        }
        let part = all.restricted(crypto).unwrap();
        assert_eq!(part.libraries().iter().map(|l| l.name).collect::<Vec<_>>(), ["openssl"]);
        assert_eq!(part.libraries()[0].libraries.keys().collect::<Vec<_>>(), ["lib/libcrypto.a"]);
        // Needs that were not measured have no restriction.
        assert_eq!(HostLibraries::measure(crypto, &prefixes).unwrap().restricted(TLS), None);
        assert_eq!(HostLibraries::measure(TLS, &prefixes).unwrap().restricted(BLS), None);
        fs::remove_dir_all(t).unwrap();
    }

    #[test]
    fn a_build_stages_verified_copies_and_refuses_changed_files() {
        let t = scratch("stage");
        let ssl = openssl(&t.join("ssl"), b"crypto archive");
        let prefix = blst(&t.join("blst"), b"archive");
        let prefixes = HostPrefixes { openssl: vec![ssl.clone()], blst: vec![prefix.clone()] };
        let measured = HostLibraries::measure(BLS, &prefixes).unwrap();
        let stage = t.join("stage");
        let staged = measured.stage(BLS, &stage).unwrap();
        assert_eq!(staged["blst"], Path::new("host-libs/blst"));
        for (path, bytes) in [
            ("host-libs/blst/lib/libblst.a", &b"archive"[..]),
            ("host-libs/blst/include/blst_aux.h", b"/* aux */\n"),
            ("host-libs/openssl/include/openssl/evp.h", b"evp.h"),
            ("host-libs/openssl/lib/libcrypto.a", b"crypto archive"),
        ] {
            assert_eq!(fs::read(stage.join(path)).unwrap(), bytes, "{path}");
        }
        // A crypto-only program stages no blst and no libssl.
        let crypto = t.join("crypto");
        let staged = measured.stage(HostNeeds { crypto: true, ..HostNeeds::default() }, &crypto).unwrap();
        assert_eq!(staged.keys().copied().collect::<Vec<_>>(), ["openssl"]);
        assert!(!crypto.join("host-libs/blst").exists() && !crypto.join("host-libs/openssl/lib/libssl.a").exists());
        // Needs outside the measurement are refused, as is every file changed since.
        let refusal = |needs, stage: &str| measured.stage(needs, &t.join(stage)).unwrap_err().iter().map(|d| d.message.clone()).collect::<String>();
        assert!(refusal(TLS, "tls").contains("was not measured for this command"));
        write(&prefix, "lib/libblst.a", b"replaced");
        assert!(refusal(BLS, "archive").contains("lib/libblst.a of the blst library") && refusal(BLS, "archive").contains("changed after it was measured"));
        write(&prefix, "lib/libblst.a", b"archive");
        write(&ssl, "include/openssl/err.h", b"replaced");
        assert!(refusal(BLS, "header").contains("include/openssl/err.h of the openssl library"));
        fs::remove_file(ssl.join("include/openssl/err.h")).unwrap();
        assert!(refusal(BLS, "removed").contains("no longer readable"));
        fs::remove_dir_all(t).unwrap();
    }
}
