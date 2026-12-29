//! The inputs of a checked host build beyond the recipe's: which installed libraries a
//! program needs, the measured content of each, the private copies a build compiles and
//! links against, and the SDK and compiler headers the host runtime's own sources read.
//!
//! A library is identified by content alone: the digest of every header a build may read
//! and of every archive it links. The directory that supplied the files is kept for
//! display and never enters an identity, so the same bytes under two prefixes are one
//! library and different bytes under one prefix are two.
//!
//! A build never passes an installed prefix to the compiler or linker. It copies the
//! measured files into its stage, checks each copy against the measurement, and uses
//! only the copies. A file that changed after it was measured stops the build.
//!
//! The host runtime is compiled from this crate's sources (`host_io.c`, `host_crypto.c`),
//! which include SDK headers the generated prelude does not. Which headers a unit reads
//! depends on its definitions and on the library headers it includes, so the inventory
//! is taken from the compiler's own dependency report for each unit, against the staged
//! library headers, and the build accepts no header outside it.

use crate::recipe::unix_provider::{self, UnixProvider};
use crate::recipe::{diagnostic, BUILD, IO};
use makoto_base::{digest, Diagnostic, Diagnostics, Digest, DigestKind, Span};
use makoto_core::{HostOp, Intrinsic, Program};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

/// Names the blst prefix. Without it the fixed candidates of [`HostPrefixes`] are tried.
pub const BLST_PREFIX: &str = "MAKOTO_BLST_PREFIX";
const OPENSSL_ROOT: &str = "/opt/homebrew/opt/openssl@3";

/// What the host operations of a program, and its tasks, require of a checked host build.
///
/// A value is built from host operations and the `thread` effect alone (`of`, `thread`,
/// `of_program`, `with`), so a library need never comes without the runtime, nor BLS
/// without cryptography.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct HostNeeds {
    runtime: bool,
    tls: bool,
    crypto: bool,
    bls: bool,
}

impl HostNeeds {
    /// An operation of the external host runtime, which is every host operation but the
    /// byte wipe: the runtime is compiled and linked.
    pub fn runtime(self) -> bool {
        self.runtime
    }

    /// A TLS operation: the host runtime is compiled against OpenSSL and links `libssl`.
    pub fn tls(self) -> bool {
        self.tls
    }

    /// A cryptographic operation: the crypto runtime is compiled and `libcrypto` linked.
    pub fn crypto(self) -> bool {
        self.crypto
    }

    /// BLS signing: the crypto runtime is compiled against blst and links its archive.
    pub fn bls(self) -> bool {
        self.bls
    }

    /// What one host operation requires. The checked host build and the plan of a
    /// command both decide from this function.
    pub fn of(op: HostOp) -> Self {
        Self {
            runtime: op.needs_external_runtime(),
            tls: matches!(op, HostOp::TlsConnect | HostOp::TlsVerified | HostOp::TlsPeerDer | HostOp::TlsClient | HostOp::TlsAlpn | HostOp::TlsServer | HostOp::TlsServerNoClientAuth),
            crypto: op.is_crypto(),
            bls: op == HostOp::BlsSign,
        }
    }

    /// [0.2] What the `thread` effect requires: the runtime's units (the scheduler, the
    /// context switch, and the host units its process start and reactor use) and no
    /// library, which is what a file operation requires.
    pub fn thread() -> Self {
        Self { runtime: true, ..Self::default() }
    }

    /// What `program` requires: its declared host operations and, when the emitter
    /// starts it through `mk_rt_main` to run tasks (a 0.2 program with the `thread`
    /// effect), the runtime.
    pub fn of_program(program: &Program) -> Self {
        let ops = program
            .fns
            .iter()
            .filter_map(|f| match f.intrinsic {
                Some(Intrinsic::Host(op)) => Some(Self::of(op)),
                Some(Intrinsic::Heap(makoto_core::HeapOp::VecEnvCopy)) => Some(Self::thread()),
                _ => None,
            })
            .fold(Self::default(), Self::with);
        if crate::profile::uses_02(program) && crate::profile::uses_thread(program) {
            ops.with(Self::thread())
        } else {
            ops
        }
    }

    pub fn with(self, other: Self) -> Self {
        Self {
            runtime: self.runtime || other.runtime,
            tls: self.tls || other.tls,
            crypto: self.crypto || other.crypto,
            bls: self.bls || other.bls,
        }
    }

    pub fn is_empty(self) -> bool {
        self == Self::default()
    }

    /// Whether the static OpenSSL provider of macOS and Linux supplies what is needed
    /// beyond the runtime. It holds no blst, so BLS signing is outside it.
    pub fn within_unix_provider(self) -> bool {
        self.runtime && (self.tls || self.crypto) && !self.bls
    }

    /// These needs without BLS signing: what the plan of a release binds of the static
    /// OpenSSL provider when the sources also name BLS signing. A program that uses it is
    /// refused by its own needs, whatever its plan bound.
    pub fn without_bls(self) -> Self {
        Self { bls: false, ..self }
    }

    /// Whether everything `other` requires is required here too.
    pub fn covers(self, other: Self) -> bool {
        self.with(other) == self
    }
}

/// One translation unit of the host runtime, as a checked host build compiles it.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Unit {
    /// The source and its definitions: what identifies the unit in a measurement.
    pub name: &'static str,
    /// The file the source is staged as.
    pub source: &'static str,
    pub object: &'static str,
    pub text: &'static str,
    pub defines: &'static [&'static str],
    /// The staged libraries whose `include` directory the unit is compiled against.
    pub includes: &'static [&'static str],
    /// The runtime's own headers, by name and text, staged beside the source. Like the
    /// source they are this crate's text, so a dependency report may name them.
    pub headers: &'static [(&'static str, &'static str)],
}

#[cfg(target_os = "linux")]
mod mimalloc;

const HOST_IO: &str = include_str!("host_io.c");
const HOST_NET: &str = include_str!("host_net.c");
const HOST_CRYPTO: &str = include_str!("host_crypto.c");
const RT_SCHED: &str = include_str!("rt_sched.c");
// The component identity and the compiled assembly always select the same ABI.
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const SWITCH_ABI: (&str, &str, &str) =
    ("context-switch-x86_64/1", "rt_switch_x86_64.S", include_str!("rt_switch_x86_64.S"));
#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
const SWITCH_ABI: (&str, &str, &str) =
    ("context-switch-arm64/1", "rt_switch_arm64.S", include_str!("rt_switch_arm64.S"));
/// The ABI of the runtime and the declarations its units share.
const RT_HEADERS: &[(&str, &str)] = &[
    ("rt_abi.h", include_str!("rt_abi.h")),
    ("rt_internal.h", include_str!("rt_internal.h")),
    #[cfg(target_os = "linux")]
    ("mimalloc.h", mimalloc::HEADER),
];

const fn unit(name: &'static str, source: &'static str, object: &'static str, text: &'static str) -> Unit {
    Unit { name, source, object, text, defines: &[], includes: &[], headers: RT_HEADERS }
}

/// Files, environment, clocks, randomness, console and the handle table.
const HOST: Unit = unit("host.c", "host.c", "host.o", HOST_IO);
/// `MK_OPENSSL` makes the runtime's start-up settle OpenSSL's configuration.
const HOST_OPENSSL: Unit = Unit { name: "host.c -DMK_OPENSSL", defines: &["MK_OPENSSL"], includes: &["openssl"], ..HOST };
/// Sockets; with `MK_TLS`, the TLS client over them.
const NET: Unit = unit("host_net.c", "host_net.c", "host_net.o", HOST_NET);
const NET_TLS: Unit = Unit { name: "host_net.c -DMK_TLS", defines: &["MK_TLS"], includes: &["openssl"], ..NET };
/// The heap, the task scheduler, locks, the reactor and the blocking pool that every
/// other unit waits through, and its context switch.
const SCHED: Unit = unit("rt_sched.c", "rt_sched.c", "rt_sched.o", RT_SCHED);
const SWITCH: Unit = Unit { headers: &[], ..unit(SWITCH_ABI.1, SWITCH_ABI.1, "rt_switch.o", SWITCH_ABI.2) };
const CRYPTO: Unit = Unit { includes: &["openssl"], ..unit("host_crypto.c", "host_crypto.c", "host_crypto.o", HOST_CRYPTO) };
const CRYPTO_BLS: Unit = Unit { name: "host_crypto.c -DMK_BLS", defines: &["MK_BLS"], includes: &["openssl", "blst"], ..CRYPTO };

/// The units a build compiles for a program whose host operations need exactly `needs`.
pub(crate) fn compiled_units(needs: HostNeeds) -> Vec<&'static Unit> {
    if !needs.runtime {
        return Vec::new();
    }
    let host = if needs.tls || needs.crypto { &HOST_OPENSSL } else { &HOST };
    let mut units = vec![host, if needs.tls { &NET_TLS } else { &NET }, &SCHED, &SWITCH];
    #[cfg(target_os = "linux")]
    units.push(&mimalloc::ALLOCATOR);
    if needs.crypto {
        units.push(if needs.bls { &CRYPTO_BLS } else { &CRYPTO });
    }
    units
}

/// Every set of needs a program can have: what some set of host operations requires.
fn every_needs() -> impl Iterator<Item = HostNeeds> {
    let kinds = [HostOp::Open, HostOp::TlsVerified, HostOp::ChachaSeal, HostOp::BlsSign].map(HostNeeds::of);
    (0u8..16).map(move |bits| {
        kinds.iter().enumerate().filter(|(kind, _)| bits >> kind & 1 != 0).fold(HostNeeds::default(), |all, (_, kind)| all.with(*kind))
    })
}

/// The units a build may compile for any program whose needs lie within `needs`.
///
/// A plan reads its needs from source text, before the front end, and that reading can
/// name more than the compiled program uses: a local called `os_tls_verified` in a
/// program that only opens files. The build then compiles the units of the smaller
/// needs, here `host.c` without OpenSSL, and those must be in the approved inventory too.
pub(crate) fn reachable_units(needs: HostNeeds) -> Vec<&'static Unit> {
    let mut units: Vec<&'static Unit> = Vec::new();
    for part in every_needs().filter(|part| needs.covers(*part)) {
        for unit in compiled_units(part) {
            if !units.contains(&unit) {
                units.push(unit);
            }
        }
    }
    units.sort_by_key(|unit| unit.name);
    units
}

/// What one unit reads beyond its own source: SDK and compiler headers, and staged
/// copies of measured library headers.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct UnitHeaders {
    /// Each SDK or compiler header by the path the compiler reports, which a build
    /// compares.
    pub files: BTreeMap<PathBuf, Digest>,
    /// The same headers by their names below the SDK and the compiler (`sdk/usr/include/
    /// netdb.h`, `resource/include/stdarg.h`), which the identity is computed from.
    pub logical: BTreeMap<String, Digest>,
    /// The library headers the unit read, by their names in the unit's directory as the
    /// including text spells them (`host-libs/openssl/include/openssl/ssl.h`). Their
    /// contents are in the library's identity. Which of them a unit reads, and under
    /// which spelling, is bound here: a stage on a volume that ignores case finds a
    /// header that one on a volume that does not would miss.
    pub staged: BTreeSet<String>,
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
    /// Digest of the sorted header inventory. The Windows static provider
    /// uses the complete provider lock, including the bridge source digests.
    pub headers: Digest,
    /// Each header a build may read, by its path below the prefix.
    pub header_files: BTreeMap<String, Digest>,
    /// Each archive a build links, by its path below the prefix.
    pub libraries: BTreeMap<String, Digest>,
}

/// What was measured for one set of needs: the installed libraries and, once
/// [`HostLibraries::inventoried`], the headers of the host runtime's units.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct HostLibraries {
    needs: HostNeeds,
    libraries: Vec<HostLibrary>,
    /// The inventoried units of the host runtime, by [`Unit::name`].
    runtime: BTreeMap<&'static str, UnitHeaders>,
    /// Windows release builds read only compiler-staged headers.
    windows_headers: Option<Digest>,
    /// Set when the OpenSSL among `libraries` is the provisioned static provider of macOS
    /// and Linux. An installed OpenSSL never has it, whatever its bytes are.
    unix_provider: Option<UnixProvider>,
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

pub(crate) fn headers_digest(files: &BTreeMap<String, Digest>) -> Digest {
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
    /// The provider is a single static link unit. Keep it only for commands
    /// that actually use external operations and never consult the process
    /// environment again after the plan is sealed.
    pub fn windows_provider() -> Result<Self, Diagnostics> {
        let library = crate::recipe::windows::provider::measure()?;
        Ok(Self {
            needs: HostNeeds { runtime: true, tls: true, crypto: true, bls: true },
            libraries: vec![library],
            windows_headers: Some(crate::recipe::windows::provider::headers()),
            ..Self::default()
        })
    }

    /// This measurement with the static OpenSSL provider that `MAKOTO_UNIX_CRYPTO` names,
    /// for the native target. It supplies TLS and cryptography without BLS signing. What
    /// was inventoried is kept. A measurement that holds an installed library is refused:
    /// the provider and an installed OpenSSL are never one measurement.
    pub fn with_unix_provider(&self) -> Result<Self, Diagnostics> {
        self.with_measured_provider(unix_provider::measure)
    }

    /// As [`Self::with_unix_provider`], for the directory `root`. For tests of callers.
    /// Whether a release accepts the provider is still this compiler's own list.
    #[doc(hidden)]
    pub fn with_unix_provider_at(&self, root: &Path) -> Result<Self, Diagnostics> {
        self.with_measured_provider(|| unix_provider::measure_native(root))
    }

    pub(crate) fn with_measured_provider(
        &self,
        measure: impl FnOnce() -> Result<(HostLibrary, UnixProvider), Diagnostics>,
    ) -> Result<Self, Diagnostics> {
        if !self.libraries.is_empty() || self.windows_headers.is_some() {
            return Err(diagnostic(BUILD, "the static OpenSSL provider cannot extend a measurement that holds another library"));
        }
        let (library, provider) = measure()?;
        let supplied = HostNeeds { runtime: true, tls: true, crypto: true, bls: false };
        Ok(Self { needs: self.needs.with(supplied), libraries: vec![library], unix_provider: Some(provider), ..self.clone() })
    }

    pub(crate) fn unix_provider(&self) -> Option<&UnixProvider> {
        self.unix_provider.as_ref()
    }

    /// The runtime components of a release that links the static OpenSSL provider for these
    /// needs. Reading the provider's files is enough, no native tool runs. A provider that
    /// this compiler does not name for releases is refused here too, so that a verifier
    /// which never rebuilds the program does not accept one.
    pub fn provider_release_components(&self) -> Result<Vec<(&'static str, Digest)>, Diagnostics> {
        const REFUSAL: &str = "the runtime components of this release need the static OpenSSL provider of this host";
        let admitted = match crate::Target::native() {
            Some(target) => unix_provider::admitted(self, target, true, REFUSAL)?,
            None => None,
        };
        admitted.ok_or_else(|| diagnostic(BUILD, REFUSAL))?;
        Ok(self.runtime_components())
    }

    /// The digest of the lock of the static OpenSSL provider, when this measurement holds it.
    pub fn unix_provider_lock(&self) -> Option<Digest> {
        self.unix_provider.map(|provider| provider.lock)
    }

    /// The measurement that covers no library: a program without these operations.
    pub fn none() -> Self {
        Self::default()
    }

    /// Digests of the native embedded runtime, available during source
    /// verification without running native tools or reading installed libraries.
    /// The release recipe additionally binds the headers read on the build host.
    pub fn embedded_runtime_components() -> Vec<(&'static str, Digest)> {
        if cfg!(windows) {
            return crate::recipe::windows::services::components();
        }
        Self { needs: HostNeeds::thread(), ..Self::default() }.runtime_components()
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
        Ok(Self { needs, libraries: libraries.into_values().collect(), ..self.clone() })
    }

    /// This measurement with the header inventory of every unit of the host runtime
    /// that a build within `needs` may compile. A unit already inventoried is kept and
    /// never read again. The libraries of `needs` must be measured: a unit is
    /// inventoried against their staged headers. A header that two units read with
    /// different bytes changed while the runtime was inventoried, and is an error.
    pub fn inventoried(&self, needs: HostNeeds, recipe: &crate::Recipe) -> Result<Self, Diagnostics> {
        if recipe.target().is_windows() && needs.runtime() {
            if needs != HostNeeds::thread() || self.needs != needs || !self.libraries.is_empty() {
                return Err(diagnostic(BUILD, "Windows services exclude external TLS and crypto libraries"));
            }
            let mut measured = self.clone();
            measured.windows_headers = Some(crate::recipe::windows::services::header_digest());
            return Ok(measured);
        }
        self.inventoried_by(needs, |units| crate::recipe::inventory_units(units, self, recipe))
    }

    /// As [`Self::inventoried`], with the inventory of the missing units supplied by
    /// `inventory`, one result per unit in order.
    pub(crate) fn inventoried_by(
        &self,
        needs: HostNeeds,
        inventory: impl FnOnce(&[&'static Unit]) -> Result<Vec<UnitHeaders>, Diagnostics>,
    ) -> Result<Self, Diagnostics> {
        if !self.needs.covers(needs) {
            return Err(diagnostic(BUILD, "the host runtime can be inventoried only against host libraries that were measured"));
        }
        let missing: Vec<_> = reachable_units(needs).into_iter().filter(|unit| !self.runtime.contains_key(unit.name)).collect();
        let mut measured = self.clone();
        if !missing.is_empty() {
            let headers = inventory(&missing)?;
            assert_eq!(headers.len(), missing.len(), "one inventory per unit");
            measured.runtime.extend(missing.iter().map(|unit| unit.name).zip(headers));
        }
        // One name, one content: a header that two units read with different bytes
        // changed while they were inventoried, and no build could read both.
        let mut contents: BTreeMap<&str, Digest> = BTreeMap::new();
        for (name, value) in measured.runtime.values().flat_map(|unit| &unit.logical) {
            if contents.insert(name, *value).is_some_and(|other| other != *value) {
                return Err(diagnostic(BUILD, &format!("{name}, a header of the host runtime, changed while the runtime was inventoried")));
            }
        }
        Ok(measured)
    }

    /// This measurement with a stand-in for the header inventory, for tests of callers
    /// that keep and compare measurements where the native tools are absent: each unit
    /// within `needs` is recorded as reading one header of its own whose content is
    /// `bytes`. A stand-in names no file a compiler reads, so a build against it is
    /// refused.
    #[doc(hidden)]
    pub fn with_stand_in_inventory(&self, needs: HostNeeds, bytes: &[u8]) -> Result<Self, Diagnostics> {
        let stand_in = |unit: &&Unit| UnitHeaders {
            logical: BTreeMap::from([(format!("stand-in/{}", unit.name), digest(DigestKind::Tool, bytes))]),
            ..UnitHeaders::default()
        };
        self.inventoried_by(needs, |units| Ok(units.iter().map(stand_in).collect()))
    }

    /// The identity of what the host runtime reads in a build within these needs: a
    /// digest of, for every unit such a build may compile in the order of their names,
    /// the unit's name, the sorted names of the library headers it reads, and the
    /// sorted `(name, content digest)` list of the SDK and compiler headers it reads.
    /// Each unit has its own list, so the identity says which unit reads which header:
    /// a build compares the report of each unit with that unit's list. `None` when the
    /// needs include no external host operation, or when a unit has not been
    /// inventoried.
    pub fn runtime_headers(&self) -> Option<Digest> {
        if self.windows_headers.is_some() {
            return self.windows_headers;
        }
        let units = reachable_units(self.needs);
        if units.is_empty() {
            return None;
        }
        let mut inventory = String::from("makoto.host-runtime.headers.v1\n");
        for unit in units {
            let headers = self.runtime.get(unit.name)?;
            inventory.push_str(&format!("unit {}\n", unit.name));
            for name in &headers.staged {
                inventory.push_str(&format!("library {name}\n"));
            }
            for (name, digest) in &headers.logical {
                inventory.push_str(&format!("{name} {digest}\n"));
            }
        }
        Some(digest(DigestKind::Tool, inventory.as_bytes()))
    }

    /// Whether a build within these needs can check every header it reads: the needs
    /// include no external host operation, or each of its units is inventoried.
    pub fn binds_runtime(&self) -> bool {
        self.windows_headers.is_some() ||
        reachable_units(self.needs).iter().all(|unit| self.runtime.contains_key(unit.name))
    }

    /// The header inventory of one unit, if it was taken.
    pub(crate) fn unit_headers(&self, unit: &Unit) -> Option<&UnitHeaders> {
        self.runtime.get(unit.name)
    }

    /// The part of this measurement a build with `needs` uses: the libraries it reads,
    /// the archives it links and the inventoried units it may compile, and nothing else
    /// that was measured. `None` when `needs` asks for a library that was not measured.
    ///
    /// A process keeps one growing measurement and may plan several roots. Each root's
    /// identity is the restriction to its own needs, so it does not depend on which
    /// other roots the process measured first.
    pub fn restricted(&self, needs: HostNeeds) -> Option<Self> {
        if !self.needs.covers(needs) {
            return None;
        }
        if self.windows_headers.is_some() {
            if !needs.runtime() {
                return Some(Self::default());
            }
            if needs == HostNeeds::thread() {
                return Some(Self {
                    needs, windows_headers: Some(crate::recipe::windows::services::header_digest()),
                    ..Self::default()
                });
            }
            return Some(Self { needs, ..self.clone() });
        }
        let libraries: Vec<_> = self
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
        let units = reachable_units(needs);
        let runtime = self.runtime.iter().filter(|(name, _)| units.iter().any(|unit| unit.name == **name)).map(|(name, headers)| (*name, headers.clone())).collect();
        // A build that links no library has no provider: it is the same build, with the
        // same identity, whether or not the process measured one.
        let unix_provider = self.unix_provider.filter(|_| !libraries.is_empty());
        Some(Self { needs, libraries, runtime, windows_headers: self.windows_headers.filter(|_| needs.runtime()), unix_provider })
    }

    /// The measured runtime inputs a build within these needs links, by component id in
    /// id order, as an Ofuda certificate's `runtime.components` lists them (05 §11.5):
    /// the runtime's own sources (`host-runtime/2`: the host units and their headers;
    /// `scheduler/1`; the context switch) and each linked library, by the digests of its
    /// headers and archives. Empty when the needs include no external host operation.
    /// The macOS allocator is libSystem's, which the recipe itself binds, so no
    /// `allocator` component is listed here.
    pub fn runtime_components(&self) -> Vec<(&'static str, Digest)> {
        if !self.needs.runtime {
            return Vec::new();
        }
        if self.windows_headers.is_some() {
            let mut components = crate::recipe::windows::services::components();
            for library in &self.libraries {
                components.push((library.name, library.headers));
            }
            components.sort_unstable_by_key(|(id, _)| *id);
            return components;
        }
        let sources = |id: &str, files: &[(&str, &str)]| {
            let mut text = format!("makoto.runtime-component.v1\n{id}\n");
            for (name, bytes) in files {
                text.push_str(&format!("{name} {}\n", digest(DigestKind::Tool, bytes.as_bytes())));
            }
            digest(DigestKind::Tool, text.as_bytes())
        };
        let host = [RT_HEADERS, &[("host_io.c", HOST_IO), ("host_net.c", HOST_NET), ("host_crypto.c", HOST_CRYPTO)]].concat();
        let mut components = vec![
            (SWITCH_ABI.0, sources(SWITCH_ABI.0, &[(SWITCH_ABI.1, SWITCH_ABI.2)])),
            ("host-runtime/2", sources("host-runtime/2", &host)),
            ("scheduler/1", sources("scheduler/1", &[("rt_sched.c", RT_SCHED)])),
        ];
        #[cfg(target_os = "linux")]
        {
            let unit = &mimalloc::ALLOCATOR;
            let mut files = unit.headers.to_vec();
            files.push((unit.source, unit.text));
            components.push((mimalloc::ID, sources(mimalloc::ID, &files)));
        }
        if let Some(provider) = &self.unix_provider {
            // The lock names every header and both archives.
            components.push((unix_provider::ID, provider.lock));
        }
        for library in self.libraries.iter().filter(|library| self.unix_provider.is_none() || library.name != OPENSSL.name) {
            let mut text = format!("makoto.runtime-component.v1\n{}\nheaders {}\n", library.name, library.headers);
            for (path, value) in &library.libraries {
                text.push_str(&format!("{path} {value}\n"));
            }
            components.push((library.name, digest(DigestKind::Tool, text.as_bytes())));
        }
        components.sort_by_key(|(id, _)| *id);
        components
    }

    /// Measure the libraries `needs` requires.
    pub fn measure(needs: HostNeeds, prefixes: &HostPrefixes) -> Result<Self, Diagnostics> {
        Self::none().extended(needs, prefixes)
    }

    /// The staged archives a recipe with this measurement links, by path below the stage
    /// and in link order: `libssl` before the `libcrypto` it calls.
    pub(crate) fn linked_archives(&self) -> Vec<PathBuf> {
        let mut archives = Vec::new();
        if self.needs.tls {
            archives.push(PathBuf::from("host-libs/openssl/lib/libssl.a"));
        }
        if self.needs.tls || self.needs.crypto {
            archives.push(PathBuf::from("host-libs/openssl/lib/libcrypto.a"));
        }
        if self.needs.bls {
            archives.push(PathBuf::from("host-libs/blst/lib/libblst.a"));
        }
        archives
    }

    /// Copy the archives a build with `needs` links into `stage/host-libs/<name>`,
    /// refusing any file whose bytes are not the measured ones. Returns each staged
    /// library's directory relative to `stage`, by name.
    pub(crate) fn stage_archives(&self, needs: HostNeeds, stage: &Path) -> Result<BTreeMap<&'static str, PathBuf>, Diagnostics> {
        if !self.needs.covers(needs) {
            return Err(unmeasured());
        }
        let mut staged = BTreeMap::new();
        for library in &self.libraries {
            let archives = archives(library.name, needs);
            if !archives.is_empty() {
                let files = archives.iter().map(|&path| (path, library.libraries.get(path).expect("an archive of covered needs is measured")));
                staged.insert(library.name, library.stage(files, stage)?);
            }
        }
        Ok(staged)
    }

    /// Copy the headers of the libraries `unit` is compiled against into
    /// `stage/host-libs/<name>`, with the same check and result. A unit is inventoried
    /// and compiled in a directory that holds these copies and its source and nothing
    /// else, so what it reads does not depend on the other libraries of a program.
    pub(crate) fn stage_headers(&self, unit: &Unit, stage: &Path) -> Result<BTreeMap<&'static str, PathBuf>, Diagnostics> {
        let mut staged = BTreeMap::new();
        for &name in unit.includes {
            let library = self.libraries.iter().find(|library| library.name == name).ok_or_else(unmeasured)?;
            let files = library.header_files.iter().map(|(path, digest)| (path.as_str(), digest));
            staged.insert(library.name, library.stage(files, stage)?);
        }
        Ok(staged)
    }
}

fn unmeasured() -> Diagnostics {
    diagnostic(BUILD, "the checked host build needs a host library that was not measured for this command")
}

impl HostLibrary {
    /// Copy `files` of this library into `stage/host-libs/<name>` and return that
    /// directory relative to `stage`. A file that is not the measured one is refused.
    ///
    /// Each copy is a new file. Two measured files whose names differ only in case are
    /// one name in a stage on a volume that ignores case, where the second copy would
    /// replace the verified first: that is refused, and nothing in a stage is ever
    /// written twice.
    fn stage<'a>(&self, files: impl Iterator<Item = (&'a str, &'a Digest)>, stage: &Path) -> Result<PathBuf, Diagnostics> {
        let relative = Path::new("host-libs").join(self.name);
        for (path, expected) in files {
            let bytes = fs::read(self.location.join(path)).map_err(|_| {
                diagnostic(BUILD, &format!("{path} of the {} library is no longer readable in {}", self.name, self.location.display()))
            })?;
            if digest(DigestKind::Tool, &bytes) != *expected {
                return Err(diagnostic(
                    BUILD,
                    &format!("{path} of the {} library in {} changed after it was measured", self.name, self.location.display()),
                ));
            }
            let copy = stage.join(&relative).join(path);
            fs::create_dir_all(copy.parent().expect("a staged file has a directory"))
                .and_then(|()| fs::OpenOptions::new().write(true).create_new(true).open(&copy))
                .and_then(|mut file| std::io::Write::write_all(&mut file, &bytes))
                .map_err(|error| match error.kind() {
                    std::io::ErrorKind::AlreadyExists => {
                        diagnostic(BUILD, &format!("{path} of the {} library has the name of another staged file in the build stage", self.name))
                    }
                    _ => diagnostic(IO, "could not stage a host library"),
                })?;
        }
        Ok(relative)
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

    const FILES: HostNeeds = HostNeeds { runtime: true, tls: false, crypto: false, bls: false };
    const CRYPTO: HostNeeds = HostNeeds { crypto: true, ..FILES };
    const BLS: HostNeeds = HostNeeds { bls: true, ..CRYPTO };
    const TLS: HostNeeds = HostNeeds { tls: true, ..FILES };

    fn identity(libraries: &HostLibraries) -> Vec<(&str, Digest, BTreeMap<String, Digest>)> {
        libraries.libraries().iter().map(|l| (l.name, l.headers, l.libraries.clone())).collect()
    }

    #[test]
    fn needs_follow_the_host_operations() {
        // The byte wipe is compiled into the program; every other operation is the runtime's.
        assert!(HostNeeds::of(HostOp::Wipe).is_empty());
        assert_eq!(HostNeeds::of(HostOp::Read), FILES);
        assert_eq!(HostNeeds::of(HostOp::Random), FILES);
        assert_eq!(HostNeeds::of(HostOp::TlsPeerDer), TLS);
        assert_eq!(HostNeeds::of(HostOp::TlsClient), TLS);
        assert_eq!(HostNeeds::of(HostOp::TlsServer), TLS);
        assert_eq!(HostNeeds::of(HostOp::TlsServerNoClientAuth), TLS);
        assert_eq!(HostNeeds::of(HostOp::TlsAlpn), TLS);
        assert_eq!(HostNeeds::of(HostOp::ChachaSeal), CRYPTO);
        assert_eq!(HostNeeds::of(HostOp::BlsSign), BLS);
        assert!(BLS.with(TLS).covers(TLS) && !BLS.covers(TLS) && TLS.covers(HostNeeds::default()));
        assert!(TLS.covers(FILES) && !FILES.covers(TLS));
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
        let crypto = HostLibraries::measure(CRYPTO, &prefixes).unwrap();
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
        let crypto = CRYPTO;
        let all = HostLibraries::measure(BLS.with(TLS), &prefixes).unwrap();
        // Whatever else a process measured first, each set of needs has one identity.
        for needs in [HostNeeds::default(), FILES, crypto, TLS, BLS, BLS.with(TLS)] {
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
        // A link reads the archives of its needs, and a unit's compile the headers of the
        // libraries the unit is compiled against. Neither stage holds anything else.
        let stage = t.join("stage");
        let staged = measured.stage_archives(BLS, &stage).unwrap();
        assert_eq!(staged["blst"], Path::new("host-libs/blst"));
        assert_eq!(fs::read(stage.join("host-libs/blst/lib/libblst.a")).unwrap(), b"archive");
        assert_eq!(fs::read(stage.join("host-libs/openssl/lib/libcrypto.a")).unwrap(), b"crypto archive");
        assert!(!stage.join("host-libs/blst/include").exists() && !stage.join("host-libs/openssl/include").exists());
        // A crypto-only program stages no blst and no libssl.
        let crypto = t.join("crypto");
        let staged = measured.stage_archives(CRYPTO, &crypto).unwrap();
        assert_eq!(staged.keys().copied().collect::<Vec<_>>(), ["openssl"]);
        assert!(!crypto.join("host-libs/blst").exists() && !crypto.join("host-libs/openssl/lib/libssl.a").exists());
        let headers = t.join("headers");
        assert_eq!(measured.stage_headers(&CRYPTO_BLS, &headers).unwrap(), staged_names(&["blst", "openssl"]));
        assert_eq!(fs::read(headers.join("host-libs/blst/include/blst_aux.h")).unwrap(), b"/* aux */\n");
        assert_eq!(fs::read(headers.join("host-libs/openssl/include/openssl/evp.h")).unwrap(), b"evp.h");
        assert!(!headers.join("host-libs/blst/lib").exists() && !headers.join("host-libs/openssl/lib").exists());
        // The TLS unit of the same program is compiled against OpenSSL alone, and the
        // plain unit against no library: blst's headers are not in their directories.
        let tls = t.join("tls-unit");
        assert_eq!(measured.stage_headers(&HOST_OPENSSL, &tls).unwrap(), staged_names(&["openssl"]));
        assert!(tls.join("host-libs/openssl/include/openssl/evp.h").is_file() && !tls.join("host-libs/blst").exists());
        assert!(measured.stage_headers(&HOST, &t.join("plain-unit")).unwrap().is_empty() && !t.join("plain-unit").exists());
        // Needs outside the measurement are refused, as is every file changed since.
        let message = |refused: Diagnostics| refused.iter().map(|d| d.message.clone()).collect::<String>();
        let refusal = |needs, stage: &str| message(measured.stage_archives(needs, &t.join(stage)).unwrap_err());
        assert!(refusal(TLS, "tls").contains("was not measured for this command"));
        let files = HostLibraries::measure(FILES, &prefixes).unwrap();
        assert!(message(files.stage_headers(&super::CRYPTO, &t.join("unmeasured")).unwrap_err()).contains("was not measured for this command"));
        write(&prefix, "lib/libblst.a", b"replaced");
        assert!(refusal(BLS, "archive").contains("lib/libblst.a of the blst library") && refusal(BLS, "archive").contains("changed after it was measured"));
        write(&prefix, "lib/libblst.a", b"archive");
        let header = |stage: &str| message(measured.stage_headers(&super::CRYPTO, &t.join(stage)).unwrap_err());
        write(&ssl, "include/openssl/err.h", b"replaced");
        assert!(header("header").contains("include/openssl/err.h of the openssl library"));
        fs::remove_file(ssl.join("include/openssl/err.h")).unwrap();
        assert!(header("removed").contains("no longer readable"));
        write(&ssl, "include/openssl/err.h", b"err.h");
        // A prefix on a volume that distinguishes case can hold `blst.h` and `BLST.h`.
        // In a stage on a volume that does not, the second copy would replace the
        // verified first. No staged file is written twice: the build is refused there,
        // and where the stage distinguishes case too, both files are staged.
        let folds = prefix.join("include/BLST.h").exists();
        let mut twice = measured.clone();
        let blst = twice.libraries.iter_mut().find(|library| library.name == "blst").unwrap();
        let other = b"#include \"blst_aux.h\"\n/* other */\n";
        blst.header_files.insert("include/BLST.h".to_owned(), if folds { blst.header_files["include/blst.h"] } else { digest(DigestKind::Tool, other) });
        if !folds {
            write(&prefix, "include/BLST.h", other);
        }
        let collided = twice.stage_headers(&CRYPTO_BLS, &t.join("collision"));
        if folds {
            let collided = message(collided.unwrap_err());
            assert!(collided.contains("of the blst library has the name of another staged file"), "{collided}");
        } else {
            collided.unwrap();
            assert_eq!(fs::read(t.join("collision/host-libs/blst/include/BLST.h")).unwrap(), other);
            assert_eq!(fs::read(t.join("collision/host-libs/blst/include/blst.h")).unwrap(), b"#include \"blst_aux.h\"\n");
        }
        // Nor is a stage that already holds a copy staged into again.
        let again = message(measured.stage_archives(BLS, &stage).unwrap_err());
        assert!(again.contains("has the name of another staged file"), "{again}");
        fs::remove_dir_all(t).unwrap();
    }

    fn staged_names(names: &[&'static str]) -> BTreeMap<&'static str, PathBuf> {
        names.iter().map(|&name| (name, Path::new("host-libs").join(name))).collect()
    }

    fn names(units: Vec<&'static Unit>) -> Vec<&'static str> {
        units.into_iter().map(|unit| unit.name).collect()
    }

    fn headers(entries: &[(&str, &[u8])]) -> UnitHeaders {
        let mut headers = UnitHeaders::default();
        for (name, bytes) in entries {
            let value = digest(DigestKind::Tool, bytes);
            headers.files.insert(Path::new("/sdk").join(name), value);
            headers.logical.insert(format!("sdk/{name}"), value);
        }
        headers
    }

    /// One inventory per unit, from a table of what each unit reads.
    fn inventory(table: &'static [(&'static str, &'static [(&'static str, &'static [u8])])]) -> impl Fn(&[&'static Unit]) -> Result<Vec<UnitHeaders>, Diagnostics> {
        move |units| Ok(units.iter().map(|unit| {
            #[cfg(target_os = "linux")]
            if unit.name == mimalloc::ALLOCATOR.name {
                return headers(&[("sys/mman.h", b"mmap")]);
            }
            headers(table.iter().find(|(name, _)| *name == unit.name).expect("a unit of the table").1)
        }).collect())
    }

    #[test]
    fn a_build_compiles_the_units_of_its_needs_and_a_plan_binds_every_unit_within_them() {
        assert!(compiled_units(HostNeeds::default()).is_empty() && reachable_units(HostNeeds::default()).is_empty());
        const CORE: &[&str] = &["rt_sched.c", SWITCH_ABI.1, #[cfg(target_os = "linux")] "static.c"];
        let with_core = |first: &[&'static str], last: &[&'static str]| [first, CORE, last].concat();
        assert_eq!(names(compiled_units(FILES)), with_core(&["host.c", "host_net.c"], &[]));
        assert_eq!(names(compiled_units(CRYPTO)), with_core(&["host.c -DMK_OPENSSL", "host_net.c"], &["host_crypto.c"]));
        assert_eq!(names(compiled_units(BLS)), with_core(&["host.c -DMK_OPENSSL", "host_net.c"], &["host_crypto.c -DMK_BLS"]));
        assert_eq!(names(compiled_units(TLS)), with_core(&["host.c -DMK_OPENSSL", "host_net.c -DMK_TLS"], &[]));
        assert_eq!(names(compiled_units(BLS.with(TLS))), with_core(&["host.c -DMK_OPENSSL", "host_net.c -DMK_TLS"], &["host_crypto.c -DMK_BLS"]));
        // Every runtime C unit except the allocator is compiled with the runtime's own headers.
        assert!(reachable_units(BLS.with(TLS)).iter().all(|unit| (unit.headers == RT_HEADERS) == (!unit.source.ends_with(".S") && unit.source != "static.c")));
        // Every unit that uses OpenSSL settles its configuration at start-up, and only
        // the units of a need are compiled against that need's library.
        for unit in reachable_units(BLS.with(TLS)) {
            let openssl = unit.source == "host_crypto.c" || unit.defines.contains(&"MK_OPENSSL") || unit.defines.contains(&"MK_TLS");
            assert_eq!(unit.includes.contains(&"openssl"), openssl, "{}", unit.name);
            assert_eq!(unit.includes.contains(&"blst"), unit.defines.contains(&"MK_BLS"), "{}", unit.name);
        }
        // A program with TLS settles OpenSSL's configuration in the host unit.
        assert!(compiled_units(TLS).iter().any(|unit| unit.defines == ["MK_OPENSSL"]));
        // A plan reads its needs from source text and may overstate them. The program
        // then compiles the units of smaller needs, which the plan must have bound.
        assert_eq!(names(reachable_units(FILES)), ["host.c", "host_net.c", "rt_sched.c", SWITCH_ABI.1, #[cfg(target_os = "linux")] "static.c"]);
        assert_eq!(names(reachable_units(TLS)), ["host.c", "host.c -DMK_OPENSSL", "host_net.c", "host_net.c -DMK_TLS", "rt_sched.c", SWITCH_ABI.1, #[cfg(target_os = "linux")] "static.c"]);
        assert_eq!(names(reachable_units(CRYPTO)), ["host.c", "host.c -DMK_OPENSSL", "host_crypto.c", "host_net.c", "rt_sched.c", SWITCH_ABI.1, #[cfg(target_os = "linux")] "static.c"]);
        assert_eq!(reachable_units(BLS.with(TLS)).len(), 8 + usize::from(cfg!(target_os = "linux")));
        // Needs come from host operations: a library never without the runtime, BLS
        // never without cryptography. Seven sets exist, and for each the plan's units
        // hold the units of every program within it.
        let every: Vec<_> = every_needs().collect();
        // Tasks need what a file operation needs: one of the seven sets below.
        assert_eq!(HostNeeds::thread(), HostNeeds::of(HostOp::Open));
        for needs in &every {
            assert!(needs.is_empty() || needs.runtime(), "{needs:?}");
            assert!(!needs.bls() || needs.crypto(), "{needs:?}");
            assert_eq!(*needs, [HostOp::Open, HostOp::TlsVerified, HostOp::ChachaSeal, HostOp::BlsSign]
                .into_iter()
                .map(HostNeeds::of)
                .filter(|kind| needs.covers(*kind))
                .fold(HostNeeds::default(), HostNeeds::with));
            for part in every.iter().filter(|part| needs.covers(**part)) {
                let within = reachable_units(*needs);
                assert!(compiled_units(*part).iter().all(|unit| within.contains(unit)), "{needs:?} {part:?}");
                assert!(reachable_units(*part).iter().all(|unit| within.contains(unit)), "{needs:?} {part:?}");
            }
        }
        let mut distinct = every.clone();
        distinct.sort_by_key(|needs| (needs.runtime(), needs.tls(), needs.crypto(), needs.bls()));
        distinct.dedup();
        assert_eq!(distinct.len(), 7);
        // The union of two plans reaches no unit that neither reaches, so a process
        // that planned both has inventoried every unit of their union.
        for (a, b) in every.iter().flat_map(|a| every.iter().map(move |b| (a, b))) {
            let (left, right) = (reachable_units(*a), reachable_units(*b));
            assert!(reachable_units(a.with(*b)).iter().all(|unit| left.contains(unit) || right.contains(unit)), "{a:?} {b:?}");
        }
    }

    #[test]
    fn runtime_components_name_the_sources_and_the_linked_libraries() {
        let t = scratch("components");
        let prefixes = HostPrefixes { openssl: vec![openssl(&t.join("ssl"), b"crypto archive")], blst: vec![blst(&t.join("blst"), b"archive")] };
        assert!(HostLibraries::none().runtime_components().is_empty());
        let ids = |needs: HostNeeds| HostLibraries::measure(needs, &prefixes).unwrap().runtime_components().into_iter().map(|(id, _)| id).collect::<Vec<_>>();
        assert_eq!(ids(FILES), [SWITCH_ABI.0, "host-runtime/2", #[cfg(target_os = "linux")] "mimalloc/3.0.1", "scheduler/1"]);
        assert_eq!(ids(TLS), [SWITCH_ABI.0, "host-runtime/2", #[cfg(target_os = "linux")] "mimalloc/3.0.1", "openssl", "scheduler/1"]);
        assert_eq!(ids(BLS), ["blst", SWITCH_ABI.0, "host-runtime/2", #[cfg(target_os = "linux")] "mimalloc/3.0.1", "openssl", "scheduler/1"]);
        // The sources are one value whatever the libraries; a library follows its archives.
        let (files, tls) = (HostLibraries::measure(FILES, &prefixes).unwrap(), HostLibraries::measure(TLS, &prefixes).unwrap());
        assert_eq!(files.runtime_components()[1], tls.runtime_components()[1]);
        let crypto = HostLibraries::measure(CRYPTO, &prefixes).unwrap();
        let openssl = |libs: &HostLibraries| libs.runtime_components().into_iter().find(|(id, _)| *id == "openssl").unwrap();
        assert_ne!(openssl(&crypto), openssl(&tls), "libssl is linked with TLS only");
        assert_eq!(files.runtime_components(), HostLibraries::measure(FILES, &prefixes).unwrap().runtime_components());
        if cfg!(windows) {
            assert_eq!(HostLibraries::embedded_runtime_components(), crate::recipe::windows::services::components());
        } else {
            assert_eq!(files.runtime_components(), HostLibraries::embedded_runtime_components());
        }
        fs::remove_dir_all(t).unwrap();
    }

    #[test]
    fn the_runtime_identity_is_the_content_of_the_headers_its_units_read() {
        let t = scratch("runtime");
        let prefixes = HostPrefixes { openssl: vec![openssl(&t.join("ssl"), b"crypto archive")], blst: vec![blst(&t.join("blst"), b"archive")] };
        let measured = HostLibraries::measure(BLS.with(TLS), &prefixes).unwrap();
        // Libraries alone bind no header of the runtime, and a build finds no inventory.
        assert_eq!(measured.runtime_headers(), None);
        assert!(!measured.binds_runtime() && measured.unit_headers(&HOST).is_none());
        assert!(HostLibraries::none().binds_runtime() && HostLibraries::none().runtime_headers().is_none());

        const SOCKET: &[(&str, &[u8])] = &[("usr/include/stdio.h", b"stdio"), ("usr/include/sys/socket.h", b"socket")];
        const PTHREAD: (&str, &[(&str, &[u8])]) = ("rt_sched.c", &[("usr/include/pthread.h", b"pthread")]);
        const SWITCH: (&str, &[(&str, &[u8])]) = (SWITCH_ABI.1, &[("SDKSettings.json", b"settings")]);
        const NETDB: (&str, &[(&str, &[u8])]) = ("host_net.c", &[("usr/include/netdb.h", b"netdb")]);
        const TABLE: &[(&str, &[(&str, &[u8])])] = &[
            ("host.c", SOCKET),
            ("host.c -DMK_OPENSSL", &[("usr/include/stdio.h", b"stdio"), ("usr/include/sys/socket.h", b"socket"), ("usr/include/pthread.h", b"pthread")]),
            NETDB,
            ("host_net.c -DMK_TLS", &[("usr/include/sys/socket.h", b"socket"), ("usr/include/inttypes.h", b"inttypes")]),
            PTHREAD,
            SWITCH,
            ("host_crypto.c", &[("usr/include/errno.h", b"errno")]),
            ("host_crypto.c -DMK_BLS", &[("usr/include/errno.h", b"errno"), ("usr/include/stddef.h", b"stddef")]),
        ];
        const CHANGED: &[(&str, &[(&str, &[u8])])] = &[("host.c", &[("usr/include/stdio.h", b"stdio"), ("usr/include/sys/socket.h", b"another socket.h")]), NETDB, PTHREAD, SWITCH];
        const MORE: &[(&str, &[(&str, &[u8])])] = &[("host.c", &[("usr/include/stdio.h", b"stdio"), ("usr/include/sys/socket.h", b"socket"), ("usr/include/netdb.h", b"netdb")]), NETDB, PTHREAD, SWITCH];

        let plain = HostLibraries::measure(FILES, &prefixes).unwrap();
        let files = plain.inventoried_by(FILES, inventory(TABLE)).unwrap();
        let identity = files.runtime_headers().expect("an inventoried runtime");
        assert!(files.binds_runtime() && files.libraries().is_empty());
        assert_eq!(files.unit_headers(&HOST), Some(&headers(SOCKET)));
        // Two inventories that differ in one header's bytes, or in one header, are two
        // identities; the same inventory is one.
        let changed = plain.inventoried_by(FILES, inventory(CHANGED)).unwrap();
        let more = plain.inventoried_by(FILES, inventory(MORE)).unwrap();
        assert_ne!(changed.runtime_headers(), Some(identity));
        assert_ne!(more.runtime_headers(), Some(identity));
        assert_ne!(more.runtime_headers(), changed.runtime_headers());
        assert_eq!(plain.inventoried_by(FILES, inventory(TABLE)).unwrap().runtime_headers(), Some(identity));
        // The identity says which unit reads which header. Two inventories of the TLS
        // needs hold the same headers with the same bytes, and differ in the unit that
        // reads `inttypes.h`: a build of the TLS unit compares its report with the list
        // of that unit, so the two are different inputs.
        const MOVED: &[(&str, &[(&str, &[u8])])] = &[
            ("host.c", &[("usr/include/stdio.h", b"stdio"), ("usr/include/sys/socket.h", b"socket"), ("usr/include/inttypes.h", b"inttypes")]),
            ("host.c -DMK_OPENSSL", &[("usr/include/stdio.h", b"stdio"), ("usr/include/sys/socket.h", b"socket"), ("usr/include/pthread.h", b"pthread")]),
            NETDB,
            ("host_net.c -DMK_TLS", &[("usr/include/sys/socket.h", b"socket")]),
            PTHREAD,
            SWITCH,
        ];
        let tls = HostLibraries::measure(TLS, &prefixes).unwrap();
        let (approved, moved) = (tls.inventoried_by(TLS, inventory(TABLE)).unwrap(), tls.inventoried_by(TLS, inventory(MOVED)).unwrap());
        let union = |measured: &HostLibraries| measured.runtime.values().flat_map(|unit| unit.logical.clone()).collect::<BTreeMap<_, _>>();
        assert_eq!(union(&approved), union(&moved));
        assert_ne!(approved.runtime_headers(), moved.runtime_headers());
        // The library headers a unit reads are part of its list, by the names the
        // compiler reported: a stage on a volume that ignores case finds
        // `openssl/BuildConfig.h` where another finds nothing.
        let reading = |names: &[&str]| {
            tls.inventoried_by(TLS, |units| {
                let mut inventories = inventory(TABLE)(units)?;
                inventories.last_mut().unwrap().staged = names.iter().map(|name| (*name).to_owned()).collect();
                Ok(inventories)
            })
            .unwrap()
            .runtime_headers()
        };
        let (exact, folded) = (reading(&["host-libs/openssl/include/openssl/ssl.h"]), reading(&["host-libs/openssl/include/openssl/BuildConfig.h", "host-libs/openssl/include/openssl/ssl.h"]));
        assert_ne!(exact, approved.runtime_headers());
        assert_ne!(exact, folded);
        assert_eq!(exact, reading(&["host-libs/openssl/include/openssl/ssl.h"]));

        // A unit is inventoried once: a later request reads nothing again.
        let all = measured.inventoried_by(BLS.with(TLS), inventory(TABLE)).unwrap();
        assert_eq!(all.inventoried_by(TLS, |_| panic!("inventoried again")).unwrap(), all);
        assert_eq!(files.inventoried_by(FILES, |_| panic!("inventoried again")).unwrap(), files);
        // Whatever a process inventoried first, each set of needs has the identity it
        // has alone: the headers of the units a build within those needs may compile.
        for needs in [FILES, CRYPTO, TLS, BLS, BLS.with(TLS)] {
            let alone = HostLibraries::measure(needs, &prefixes).unwrap().inventoried_by(needs, inventory(TABLE)).unwrap();
            assert_eq!(all.restricted(needs).unwrap(), alone, "{needs:?}");
            assert!(alone.binds_runtime() && alone.runtime_headers().is_some(), "{needs:?}");
        }
        assert_eq!(all.restricted(FILES).unwrap().runtime_headers(), Some(identity));
        assert_eq!(all.restricted(HostNeeds::default()).unwrap().runtime_headers(), None);
        // More units, more headers: TLS adds what the TLS unit reads to what the plain
        // unit reads, since a plan of TLS needs binds both.
        assert_ne!(all.restricted(TLS).unwrap().runtime_headers(), Some(identity));
        assert_ne!(all.restricted(TLS).unwrap().runtime_headers(), all.restricted(CRYPTO).unwrap().runtime_headers());
        // A stand-in is an inventory of no file: it has an identity that follows its
        // bytes, and a build finds none of the headers it reads in it.
        let (one, two) = (plain.with_stand_in_inventory(FILES, b"one").unwrap(), plain.with_stand_in_inventory(FILES, b"two").unwrap());
        assert!(one.binds_runtime() && one.runtime_headers().is_some());
        assert_ne!(one.runtime_headers(), two.runtime_headers());
        assert_eq!(one.runtime_headers(), plain.with_stand_in_inventory(FILES, b"one").unwrap().runtime_headers());
        assert!(one.unit_headers(&HOST).unwrap().files.is_empty());
        // One header has one content. A unit inventoried after the header changed
        // disagrees with the units inventoried before, and the measurement is refused:
        // its identity would name bytes that one of its units was not compiled against.
        const LATER: &[(&str, &[(&str, &[u8])])] = &[
            ("host.c", SOCKET),
            ("host.c -DMK_OPENSSL", SOCKET),
            NETDB,
            ("host_net.c -DMK_TLS", &[("usr/include/sys/socket.h", b"another socket.h"), ("usr/include/inttypes.h", b"inttypes")]),
            PTHREAD,
            SWITCH,
        ];
        let tls = HostLibraries::measure(TLS, &prefixes).unwrap();
        let conflict = tls.inventoried_by(TLS, inventory(LATER)).unwrap_err();
        assert!(conflict.iter().any(|d| d.message.contains("sdk/usr/include/sys/socket.h") && d.message.contains("changed while the runtime was inventoried")), "{conflict:?}");
        let conflict = files.extended(TLS, &prefixes).unwrap().inventoried_by(TLS, inventory(LATER)).unwrap_err();
        assert!(conflict.iter().any(|d| d.message.contains("changed while the runtime was inventoried")), "{conflict:?}");
        // An inventory is taken against measured library headers only.
        let unmeasured = plain.inventoried_by(TLS, inventory(TABLE)).unwrap_err();
        assert!(unmeasured.iter().any(|d| d.message.contains("only against host libraries that were measured")), "{unmeasured:?}");
        fs::remove_dir_all(t).unwrap();
    }
}
