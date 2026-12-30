//! The source inventory (`kotowari/05-toolchain.md` §6.3 step 2), the source tree digest, and
//! interface digests (`kotowari/02-specification.md` §10.1).
//!
//! A verifier inventories sources **by its own rules**, never from a certificate's file list.
//! The sources of a 0.1 package are exactly:
//!
//! | Path | Role |
//! | --- | --- |
//! | `Kamotsu.toml` (required) | `manifest` |
//! | `Kotowari.toml` (optional) | `policy` |
//! | `src/main.mkt` (required); `src/<m>.mkt` for every `mod m;` (required) | `module` |
//! | `src/main.spec.mkt`, `src/<m>.spec.mkt` (optional) | `spec` |
//! | `src/main.proof.mkt`, `src/<m>.proof.mkt` (optional) | `proof` |
//! | `proofs/<module>/<item>.proof` | `script` |
//!
//! Inventory is two steps over **one immutable snapshot**, so that the bytes that are parsed
//! are the bytes that are hashed:
//!
//! 1. [`scan`] reads, once, every file that could be a source — the root files above,
//!    `Kamotsu.lock` (kept aside: it is build state, not a source), every `*.mkt` directly in
//!    `src/`, every `*.proof` directly in `proofs/<dir>/` — and rejects symbolic links,
//!    non-regular files, invalid names, misplaced scripts and case-colliding paths. Other
//!    files (generated output, version-control data, editor and OS litter, detached
//!    endorsements) are not sources and are not read.
//! 2. [`inventory`] assigns roles given the modules the root module declares (and, if known,
//!    the items of each module), and rejects every candidate that belongs to no declared
//!    module or item. The driver parses `src/main.mkt` from the snapshot to learn the
//!    declarations.
//!
//! Names are matched byte for byte against directory listings — never by opening a
//! constructed path — so a case-insensitive file system cannot substitute `Foo.mkt` for
//! `foo.mkt`. Source names derive from ASCII identifiers, so a non-ASCII candidate name is
//! rejected outright; with only ASCII names, Unicode normalization cannot make two names
//! collide, and case folding is ASCII case folding.

use crate::directory::{Directory, Kind};
use crate::names::{self, check_package_path};
use crate::ofuda::InterfaceRecord;
use crate::{canon, codes, into_diagnostics, EDITION};
use makoto_base::{digest, Diagnostic, Diagnostics, Digest, DigestKind, Span};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{self, Read};
use std::path::Path;
use std::sync::{Arc, OnceLock};

/// The role of a source file in the tree digest.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Role {
    Manifest,
    Policy,
    Module,
    Spec,
    Proof,
    Script,
}

impl Role {
    pub const ALL: [Role; 6] = [Role::Manifest, Role::Policy, Role::Module, Role::Spec, Role::Proof, Role::Script];

    pub fn as_str(self) -> &'static str {
        match self {
            Role::Manifest => "manifest",
            Role::Policy => "policy",
            Role::Module => "module",
            Role::Spec => "spec",
            Role::Proof => "proof",
            Role::Script => "script",
        }
    }

    pub fn parse(s: &str) -> Option<Role> {
        Role::ALL.into_iter().find(|r| r.as_str() == s)
    }
}

/// One `(path, role, digest)` record; `digest` is of kind `source` over the raw bytes.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct SourceRecord {
    pub path: String,
    pub role: Role,
    pub digest: Digest,
}

impl SourceRecord {
    pub(crate) fn to_json(&self) -> Value {
        json!({ "path": self.path, "role": self.role.as_str(), "digest": self.digest.to_string() })
    }
}

/// The tree digest: kind `source-tree` over the canonical JSON of the records sorted by path,
/// `[{"digest":"sha256:…","path":"…","role":"…"},…]` — exactly the `sources.files` value of
/// an Ofuda. The input order does not matter.
pub fn tree_digest(files: &[SourceRecord]) -> Digest {
    fn ordered<'a>(files: impl Iterator<Item = &'a SourceRecord>) -> Digest {
        // Retain only one temporary JSON record at a time. Use the same
        // record encoder and canonical writer as the certificate itself.
        let mut bytes = String::new();
        bytes.push('[');
        for (i, file) in files.enumerate() {
            if i != 0 {
                bytes.push(',');
            }
            makoto_base::canon::append_canonical(&mut bytes, &file.to_json())
                .expect("source records contain only strings");
        }
        bytes.push(']');
        digest(DigestKind::SourceTree, bytes.as_bytes())
    }
    if files.is_sorted_by(|a, b| a.path <= b.path) {
        return ordered(files.iter());
    }
    let mut sorted: Vec<_> = files.iter().collect();
    sorted.sort_by(|a, b| a.path.cmp(&b.path));
    ordered(sorted.into_iter())
}

#[derive(Debug)]
struct Contents {
    bytes: Vec<u8>,
    source_digest: OnceLock<Digest>,
}

/// Immutable contents of one captured file. Clones share bytes across linked
/// packages. Only the source-domain digest of these precise bytes is memoized.
#[derive(Clone, Debug)]
pub struct SnapshotFile(Arc<Contents>);

impl From<Vec<u8>> for SnapshotFile {
    fn from(bytes: Vec<u8>) -> Self {
        Self(Arc::new(Contents { bytes, source_digest: OnceLock::new() }))
    }
}

impl SnapshotFile {
    pub fn bytes(&self) -> &[u8] {
        &self.0.bytes
    }

    pub fn source_digest(&self) -> Digest {
        *self.0.source_digest.get_or_init(|| digest(DigestKind::Source, self.bytes()))
    }
}

impl PartialEq for SnapshotFile {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0) || self.bytes() == other.bytes()
    }
}

impl Eq for SnapshotFile {}

/// The candidate files of a package, read once. Paths are package-relative with `/`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Snapshot {
    files: Arc<BTreeMap<String, SnapshotFile>>,
    lock: Option<SnapshotFile>,
}

impl Snapshot {
    /// The bytes of a candidate file.
    pub fn get(&self, path: &str) -> Option<&[u8]> {
        self.files.get(path).map(SnapshotFile::bytes)
    }

    /// Candidate files in path order. The proof lock is separate build state.
    pub fn files(&self) -> impl ExactSizeIterator<Item = (&str, &SnapshotFile)> {
        self.files.iter().map(|(path, file)| (path.as_str(), file))
    }

    /// Candidate paths, ascending.
    pub fn paths(&self) -> impl Iterator<Item = &str> {
        self.files.keys().map(String::as_str)
    }

    /// The bytes of `Kamotsu.lock`, if present. Not a source.
    pub fn lock(&self) -> Option<&[u8]> {
        self.lock.as_ref().map(SnapshotFile::bytes)
    }

    /// Select the consuming root's mutable proof lock, retaining the same source bytes.
    pub fn with_lock(mut self, lock: Vec<u8>) -> Self {
        self.lock = Some(lock.into());
        self
    }

    /// A snapshot from in-memory files (for tests and for drivers that already hold the
    /// bytes), under the same rules as [`scan`]: every path must be a candidate source path,
    /// normalized, ASCII, and free of case collisions.
    pub fn from_files(files: impl IntoIterator<Item = (String, Vec<u8>)>, lock: Option<Vec<u8>>) -> Result<Snapshot, Diagnostics> {
        Self::from_shared(files.into_iter().map(|(name, bytes)| (name, bytes.into())), lock.map(Into::into))
    }

    /// Rebuild the source list around the same root lock, validating every
    /// name and collision again when assembling a package from dependencies.
    pub fn with_files(&self, files: impl IntoIterator<Item = (String, SnapshotFile)>) -> Result<Self, Diagnostics> {
        Self::from_shared(files, self.lock.clone())
    }

    /// Capture already owned buffers under the same rules as [Self::from_files].
    pub fn from_shared(files: impl IntoIterator<Item = (String, SnapshotFile)>, lock: Option<SnapshotFile>) -> Result<Self, Diagnostics> {
        let mut errs = Vec::new();
        let mut map = BTreeMap::new();
        for (path, bytes) in files {
            if let Err(why) = check_package_path(&path) {
                errs.push(dummy(codes::PATH_ESCAPE, format!("not a package path: {why}")));
                continue;
            }
            match classify(&path) {
                Ok(_) => {
                    match map.entry(path) {
                        std::collections::btree_map::Entry::Vacant(e) => { e.insert(bytes); }
                        std::collections::btree_map::Entry::Occupied(e) => {
                            errs.push(dummy(codes::INVALID_NAME, format!("`{}` is given twice", e.key())));
                        }
                    }
                }
                Err(d) => errs.push(d),
            }
        }
        errs.extend(collisions(map.keys()));
        if errs.is_empty() {
            Ok(Snapshot { files: Arc::new(map), lock })
        } else {
            Err(into_diagnostics(errs))
        }
    }
}

fn dummy(code: &str, msg: impl Into<String>) -> Diagnostic {
    Diagnostic::error(code, Span::DUMMY, msg)
}

/// What a candidate path is, by its shape alone.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Candidate<'a> {
    Root(Role),
    /// `src/<module>.mkt` etc.
    Src { module: &'a str, role: Role },
    /// `proofs/<module>/<item>.proof`.
    Script { module: &'a str, item: &'a str },
}

pub(crate) fn is_module_source_path(path: &str) -> bool {
    matches!(classify(path), Ok(Candidate::Src { .. }))
}

fn classify(path: &str) -> Result<Candidate<'_>, Diagnostic> {
    if !path.is_ascii() {
        return Err(dummy(codes::INVALID_NAME, format!("`{path}` is not an ASCII path; source names derive from ASCII identifiers")));
    }
    match path {
        "Kamotsu.toml" => return Ok(Candidate::Root(Role::Manifest)),
        "Kotowari.toml" => return Ok(Candidate::Root(Role::Policy)),
        _ => {}
    }
    let mut parts = path.split('/');
    match (parts.next(), parts.next(), parts.next(), parts.next()) {
        (Some("src"), Some(name), None, None) if name.ends_with(".mkt") => {
            let stem = &name[..name.len() - ".mkt".len()];
            let (module, role) = if let Some(m) = stem.strip_suffix(".spec") {
                (m, Role::Spec)
            } else if let Some(m) = stem.strip_suffix(".proof") {
                (m, Role::Proof)
            } else {
                (stem, Role::Module)
            };
            if names::is_identifier(module) {
                Ok(Candidate::Src { module, role })
            } else {
                Err(dummy(codes::INVALID_NAME, format!("`{path}` does not name a module file (`src/<module>.mkt`, `.spec.mkt` or `.proof.mkt`)")))
            }
        }
        (Some("proofs"), Some(module), Some(name), None) if name.ends_with(".proof") => {
            let item = &name[..name.len() - ".proof".len()];
            if !names::is_identifier(module) {
                Err(dummy(codes::INVALID_NAME, format!("`{path}`: `{module}` is not a module name")))
            } else if !names::is_item_name(item) {
                Err(dummy(codes::INVALID_NAME, format!("`{path}`: `{item}` is not an item name")))
            } else {
                Ok(Candidate::Script { module, item })
            }
        }
        (Some("proofs"), ..) if path.ends_with(".proof") => {
            Err(dummy(codes::MISPLACED_SCRIPT, format!("`{path}`: proof scripts are `proofs/<module>/<item>.proof`")))
        }
        _ => Err(dummy(codes::INVALID_NAME, format!("`{path}` is not a source path"))),
    }
}

/// Paths that collide under (ASCII) case folding.
fn collisions<'a>(paths: impl Iterator<Item = &'a String>) -> Vec<Diagnostic> {
    let mut groups: BTreeMap<String, Vec<&String>> = BTreeMap::new();
    for p in paths {
        groups.entry(p.to_ascii_lowercase()).or_default().push(p);
    }
    groups
        .values()
        .filter(|g| g.len() > 1)
        .map(|g| {
            let names: Vec<String> = g.iter().map(|p| format!("`{p}`")).collect();
            dummy(codes::CASE_COLLISION, format!("paths collide under case folding: {}", names.join(", ")))
        })
        .collect()
}

struct DirEntry {
    name: String,
    kind: Kind,
}

/// List a directory, sorted by name. Names that are not UTF-8 are reported when `strict`
/// (inside `src/` and `proofs/`) and skipped otherwise.
fn list(dir: &Directory, shown: &str, strict: bool, errs: &mut Vec<Diagnostic>) -> Vec<DirEntry> {
    let rd = match dir.entries() {
        Ok(entries) => entries,
        Err(e) => {
            errs.push(dummy(codes::INVENTORY_IO, format!("cannot list `{shown}`: {e}")));
            return Vec::new();
        }
    };
    let mut out = Vec::new();
    for entry in rd {
        let entry = match entry {
            Ok(e) => e,
            Err(e) => {
                errs.push(dummy(codes::INVENTORY_IO, format!("cannot list `{shown}`: {e}")));
                continue;
            }
        };
        let (raw, kind) = entry;
        match raw.into_string() {
            Ok(name) => out.push(DirEntry { name, kind }),
            Err(raw) => {
                if strict {
                    errs.push(dummy(codes::INVALID_NAME, format!("`{shown}/{}` is not a UTF-8 file name", raw.to_string_lossy())));
                }
            }
        }
    }
    out.sort_by(|a, b| a.name.cmp(&b.name));
    out
}

/// Read a candidate that must be a regular file (never through a symbolic link).
fn read_candidate(dir: &Directory, e: &DirEntry, path: &str, errs: &mut Vec<Diagnostic>) -> Option<Vec<u8>> {
    if e.kind == Kind::Symlink {
        errs.push(dummy(codes::SYMLINK, format!("`{path}` is a symbolic link; sources must be regular files inside the package")));
        return None;
    }
    if e.kind != Kind::File {
        errs.push(dummy(codes::NOT_REGULAR, format!("`{path}` is not a regular file")));
        return None;
    }
    match dir.open_file(&e.name).and_then(|file| read_regular(&file)) {
        Ok(b) => Some(b),
        Err(err) => {
            errs.push(dummy(codes::INVENTORY_IO, format!("cannot read `{path}`: {err}")));
            None
        }
    }
}

/// Read a newly opened source descriptor, enforcing its measured length even
/// if a writer subsequently grows the file. No path is looked up again.
pub fn read_regular(file: &fs::File) -> io::Result<Vec<u8>> {
    let metadata = file.metadata()?;
    if !metadata.is_file() {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "expected a regular file"));
    }
    read_measured(file, metadata.len())
}

fn read_measured(file: &fs::File, size: u64) -> io::Result<Vec<u8>> {
    let limit = usize::try_from(size).ok().and_then(|n| n.checked_add(1))
        .ok_or_else(|| io::Error::other("source too large to read"))?;
    let mut bytes = Vec::new();
    bytes.try_reserve_exact(limit).map_err(io::Error::other)?;
    file.take(limit as u64).read_to_end(&mut bytes)?;
    if bytes.len() as u64 != size {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "source length changed while reading"));
    }
    Ok(bytes)
}

fn child(dir: &Directory, name: &str, shown: &str, errs: &mut Vec<Diagnostic>) -> Option<Directory> {
    dir.child(name).map_err(|e| {
        errs.push(dummy(codes::INVENTORY_IO, format!("cannot open `{shown}`: {e}")));
    }).ok()
}

/// Read the candidate sources of the package at `root` into a snapshot (step 1 above).
pub fn scan(root: &Path) -> Result<Snapshot, Diagnostics> {
    scan_inputs(root, true)
}

/// Capture existing inputs before a generator creates the first source directory.
#[cfg(windows)]
pub fn scan_for_generation(root: &Path) -> Result<Snapshot, Diagnostics> {
    scan_inputs(root, false)
}

fn scan_inputs(root: &Path, require_src: bool) -> Result<Snapshot, Diagnostics> {
    let mut errs = Vec::new();
    match fs::metadata(root) {
        Ok(m) if m.is_dir() => {}
        Ok(_) => return Err(into_diagnostics(vec![dummy(codes::NOT_REGULAR, "the package root is not a directory")])),
        Err(e) => return Err(into_diagnostics(vec![dummy(codes::INVENTORY_IO, format!("cannot open the package root: {e}"))])),
    }
    let root = Directory::package(root).map_err(|e| {
        into_diagnostics(vec![dummy(codes::INVENTORY_IO, format!("cannot open the package root: {e}"))])
    })?;
    let top = list(&root, ".", false, &mut errs);
    let mut files = BTreeMap::new();
    let mut lock = None;
    let mut src = None;
    let mut proofs = None;
    for (want, required, is_dir) in [
        ("Kamotsu.toml", true, false),
        ("Kotowari.toml", false, false),
        ("Kamotsu.lock", false, false),
        ("src", require_src, true),
        ("proofs", false, true),
    ] {
        for e in top.iter().filter(|e| e.name != want && e.name.eq_ignore_ascii_case(want)) {
            errs.push(dummy(codes::CASE_COLLISION, format!("`{}` differs from `{want}` only by case", e.name)));
        }
        let Some(e) = top.iter().find(|e| e.name == want) else {
            if required {
                errs.push(dummy(codes::MISSING_SOURCE, format!("`{want}` is missing")));
            }
            continue;
        };
        if is_dir {
            if e.kind == Kind::Symlink {
                errs.push(dummy(codes::SYMLINK, format!("`{want}/` is a symbolic link")));
            } else if e.kind != Kind::Directory {
                errs.push(dummy(codes::NOT_REGULAR, format!("`{want}` is not a directory")));
            } else if want == "src" {
                src = child(&root, want, want, &mut errs);
            } else {
                proofs = child(&root, want, want, &mut errs);
            }
        } else if let Some(bytes) = read_candidate(&root, e, want, &mut errs) {
            if want == "Kamotsu.lock" {
                lock = Some(bytes.into());
            } else {
                files.insert(want.to_string(), bytes.into());
            }
        }
    }

    if let Some(dir) = src {
        for e in list(&dir, "src", true, &mut errs) {
            if !e.name.to_ascii_lowercase().ends_with(".mkt") {
                continue; // not a source
            }
            let path = format!("src/{}", e.name);
            match classify(&path) {
                Ok(_) if e.name.ends_with(".mkt") => {
                    if let Some(bytes) = read_candidate(&dir, &e, &path, &mut errs) {
                        files.insert(path, bytes.into());
                    }
                }
                Ok(_) => errs.push(dummy(codes::INVALID_NAME, format!("`{path}`: the extension is `.mkt`, in lower case"))),
                Err(d) => errs.push(d),
            }
        }
    }

    if let Some(dir) = proofs {
        for e in list(&dir, "proofs", true, &mut errs) {
            let shown = format!("proofs/{}", e.name);
            if e.kind == Kind::Symlink {
                errs.push(dummy(codes::SYMLINK, format!("`{shown}` is a symbolic link")));
            } else if e.kind == Kind::Directory {
                let Some(sub) = child(&dir, &e.name, &shown, &mut errs) else { continue };
                for s in list(&sub, &shown, true, &mut errs) {
                    if !s.name.to_ascii_lowercase().ends_with(".proof") {
                        continue; // not a script
                    }
                    let path = format!("{shown}/{}", s.name);
                    match classify(&path) {
                        Ok(_) if s.name.ends_with(".proof") => {
                            if let Some(bytes) = read_candidate(&sub, &s, &path, &mut errs) {
                                files.insert(path, bytes.into());
                            }
                        }
                        Ok(_) => errs.push(dummy(codes::INVALID_NAME, format!("`{path}`: the extension is `.proof`, in lower case"))),
                        Err(d) => errs.push(d),
                    }
                }
            } else if e.name.to_ascii_lowercase().ends_with(".proof") {
                errs.push(dummy(codes::MISPLACED_SCRIPT, format!("`{shown}`: proof scripts are `proofs/<module>/<item>.proof`")));
            }
        }
    }

    errs.extend(collisions(files.keys()));
    if errs.is_empty() {
        Ok(Snapshot { files: Arc::new(files), lock })
    } else {
        Err(into_diagnostics(errs))
    }
}

/// What the root module declares.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Declared {
    /// The modules declared by `mod` in `src/main.mkt`, in declaration order.
    pub modules: Vec<String>,
    /// If known, the item names of each module (`main` and the declared ones), example items
    /// as `@example<k>`. When given, a script for an item not listed is rejected; when
    /// `None`, scripts are checked against their module only, and the driver must reject
    /// orphans itself (appendix A2 §7).
    pub items: Option<BTreeMap<String, BTreeSet<String>>>,
}

/// The result of the inventory.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Inventory {
    /// The `(path, role, digest)` records, ascending by path.
    pub files: Vec<SourceRecord>,
    /// [`tree_digest`] of `files`.
    pub tree: Digest,
}

/// Assign roles and check the snapshot against the declarations (step 2 above).
pub fn inventory(snapshot: &Snapshot, declared: &Declared) -> Result<Inventory, Diagnostics> {
    let mut errs = Vec::new();
    let mut modules: BTreeSet<&str> = BTreeSet::new();
    let mut folded: BTreeMap<String, &str> = BTreeMap::new();
    folded.insert("main".to_string(), "main");
    for m in &declared.modules {
        if !names::is_identifier(m) {
            errs.push(dummy(codes::INVALID_MODULE, format!("`mod {}` does not name a module (an ASCII identifier)", m.escape_debug())));
        } else if m == "main" {
            errs.push(dummy(codes::INVALID_MODULE, "`main` is the root module and cannot be declared with `mod`"));
        } else if !modules.insert(m) {
            errs.push(dummy(codes::INVALID_MODULE, format!("module `{m}` is declared twice")));
        } else if let Some(prev) = folded.insert(m.to_ascii_lowercase(), m) {
            errs.push(dummy(codes::INVALID_MODULE, format!("modules `{prev}` and `{m}` collide under case folding")));
        }
    }
    let known = |m: &str| m == "main" || modules.contains(m);

    let mut records = Vec::with_capacity(snapshot.files.len());
    for (path, file) in snapshot.files.iter() {
        let role = match classify(path) {
            Err(d) => {
                errs.push(d);
                continue;
            }
            Ok(Candidate::Root(role)) => role,
            Ok(Candidate::Src { module, role }) => {
                if !known(module) {
                    let code = if folded.contains_key(&module.to_ascii_lowercase()) { codes::CASE_COLLISION } else { codes::UNDECLARED_COMPANION };
                    errs.push(dummy(code, format!("`{path}` belongs to no declared module (no `mod {module};` in src/main.mkt)")));
                    continue;
                }
                role
            }
            Ok(Candidate::Script { module, item }) => {
                if !known(module) {
                    let code = if folded.contains_key(&module.to_ascii_lowercase()) { codes::CASE_COLLISION } else { codes::SCRIPT_UNDECLARED_MODULE };
                    errs.push(dummy(code, format!("proof script `{path}` belongs to no declared module")));
                    continue;
                }
                if let Some(items) = &declared.items {
                    if !items.get(module).is_some_and(|s| s.contains(item)) {
                        errs.push(dummy(codes::SCRIPT_UNDECLARED_ITEM, format!("proof script `{path}`: module `{module}` has no item `{item}`")));
                        continue;
                    }
                }
                Role::Script
            }
        };
        records.push(SourceRecord { path: path.clone(), role, digest: file.source_digest() });
    }

    let mut required = vec!["Kamotsu.toml".to_string(), "src/main.mkt".to_string()];
    required.extend(modules.iter().map(|m| format!("src/{m}.mkt")));
    for path in required {
        if !snapshot.files.contains_key(&path) {
            errs.push(dummy(codes::MISSING_SOURCE, format!("`{path}` is missing")));
        }
    }

    if !errs.is_empty() {
        return Err(into_diagnostics(errs));
    }
    let tree = tree_digest(&records);
    Ok(Inventory { files: records, tree })
}

/// Input for one module's interface digest.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InterfaceInput {
    /// The module (`main` or a declared module) that has a spec file.
    pub module: String,
    /// The raw bytes of `src/<module>.spec.mkt`.
    pub spec: Vec<u8>,
    /// The modules whose spec items the spec file uses (other than itself).
    pub uses: BTreeSet<String>,
}

/// Interface digests (ch. 02 §10.1) of every module that has a spec file: kind `interface`
/// over the canonical JSON of
///
/// ```jsonc
/// { "edition": "2027",
///   "spec": "sha256:…",                       // source digest of the spec file's bytes
///   "uses": [ { "module": "b", "interface": "sha256:…" }, … ] }   // ascending by module
/// ```
///
/// so a change to a spec file changes its module's digest and that of every module specified
/// in terms of it, transitively, and nothing else. A use of the module itself is ignored; a
/// use of a module not in `modules` (one without a spec file) and a cycle are errors.
/// The result is ascending by module.
pub fn interface_digests(edition: &str, modules: &[InterfaceInput]) -> Result<Vec<InterfaceRecord>, Diagnostic> {
    if edition != EDITION {
        return Err(dummy(codes::INTERFACE_INVALID, format!("unknown edition \"{}\"", edition.escape_debug())));
    }
    let mut by_name = BTreeMap::new();
    for (index, m) in modules.iter().enumerate() {
        if !names::is_identifier(&m.module) {
            return Err(dummy(codes::INTERFACE_INVALID, format!("`{}` is not a module name", m.module.escape_debug())));
        }
        if by_name.insert(m.module.as_str(), index).is_some() {
            return Err(dummy(codes::INTERFACE_DUPLICATE, format!("module `{}` is given twice", m.module)));
        }
    }
    // Resolve names once, preserving the declaration checks and the sorted order of uses.
    let mut dependencies = Vec::with_capacity(modules.len());
    for m in modules {
        let mut deps = Vec::with_capacity(m.uses.len());
        for u in &m.uses {
            if u == &m.module {
                continue;
            }
            let Some(&index) = by_name.get(u.as_str()) else {
                return Err(dummy(
                    codes::INTERFACE_UNKNOWN_USE,
                    format!("the spec file of `{}` uses module `{u}`, which has no spec file", m.module),
                ));
            };
            deps.push(index);
        }
        dependencies.push(deps);
    }

    // Keep the dependency path off the call stack. Indexing active frames also avoids
    // walking the entire path to check for a cycle at each level of a long chain.
    let mut done: Vec<Option<Digest>> = vec![None; modules.len()];
    let mut active = vec![None; modules.len()];
    let mut stack = Vec::new();
    for &root in by_name.values() {
        if done[root].is_some() {
            continue;
        }
        active[root] = Some(0);
        stack.push((root, dependencies[root].iter()));
        while let Some((index, remaining)) = stack.last_mut() {
            if let Some(&next) = remaining.next() {
                if done[next].is_some() {
                    continue;
                }
                if let Some(pos) = active[next] {
                    let mut cycle: Vec<_> = stack[pos..].iter().map(|(i, _)| modules[*i].module.as_str()).collect();
                    cycle.push(&modules[next].module);
                    return Err(dummy(codes::INTERFACE_CYCLE, format!("spec files use each other in a cycle: {}", cycle.join(" -> "))));
                }
                active[next] = Some(stack.len());
                stack.push((next, dependencies[next].iter()));
                continue;
            }

            let index = *index;
            stack.pop();
            active[index] = None;
            let uses: Vec<_> = dependencies[index].iter().map(|&dep| {
                let d = done[dep].expect("dependency completed before its user");
                json!({ "module": modules[dep].module, "interface": d.to_string() })
            }).collect();
            let record = json!({
                "edition": edition,
                "spec": digest(DigestKind::Source, &modules[index].spec).to_string(),
                "uses": uses,
            });
            done[index] = Some(digest(DigestKind::Interface, canon(&record).as_bytes()));
        }
    }
    Ok(by_name.into_iter().map(|(name, index)| InterfaceRecord {
        module: name.to_owned(),
        digest: done[index].expect("every module was visited"),
    }).collect())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    /// A scratch directory under the system temporary directory, removed on drop.
    struct Scratch(PathBuf);

    impl Scratch {
        fn new(name: &str) -> Scratch {
            let dir = std::env::temp_dir().join(format!("ofuda-inventory-{}-{name}", std::process::id()));
            let _ = fs::remove_dir_all(&dir);
            fs::create_dir_all(&dir).unwrap();
            Scratch(dir)
        }

        fn write(&self, path: &str, text: &str) {
            let p = self.0.join(path);
            fs::create_dir_all(p.parent().unwrap()).unwrap();
            fs::write(p, text).unwrap();
        }
    }

    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn package(name: &str) -> Scratch {
        let s = Scratch::new(name);
        s.write("Kamotsu.toml", "[package]\n");
        s.write("Kotowari.toml", "[policy]\n");
        s.write("Kamotsu.lock", "lock\n");
        s.write("README.md", "not a source\n");
        s.write("src/main.mkt", "mod codec;\nfn main() {}\n");
        s.write("src/main.spec.mkt", "// spec\n");
        s.write("src/codec.mkt", "pub fn encode() {}\n");
        s.write("src/codec.spec.mkt", "pub fn encode();\n");
        s.write("src/codec.proof.mkt", "lemma l() {}\n");
        s.write("src/.DS_Store", "junk");
        s.write("src/notes.txt", "junk");
        s.write("proofs/codec/encode.proof", "-- @goal codec::encode#s0.bounds.1 sha256:00\n");
        s.write("proofs/codec/README", "junk");
        s.write("target/release/x", "generated");
        s
    }

    fn declared() -> Declared {
        Declared {
            modules: vec!["codec".into()],
            items: Some(BTreeMap::from([
                ("main".to_string(), BTreeSet::from(["main".to_string()])),
                ("codec".to_string(), BTreeSet::from(["encode".to_string(), "@example1".to_string()])),
            ])),
        }
    }

    fn codes_of(d: Diagnostics) -> Vec<String> {
        d.iter().map(|d| d.code.clone()).collect()
    }

    #[test]
    fn inventories_a_package() {
        let s = package("good");
        let snap = scan(&s.0).unwrap();
        assert_eq!(snap.lock(), Some(&b"lock\n"[..]));
        let inv = inventory(&snap, &declared()).unwrap();
        let got: Vec<(&str, &str)> = inv.files.iter().map(|f| (f.path.as_str(), f.role.as_str())).collect();
        assert_eq!(
            got,
            vec![
                ("Kamotsu.toml", "manifest"),
                ("Kotowari.toml", "policy"),
                ("proofs/codec/encode.proof", "script"),
                ("src/codec.mkt", "module"),
                ("src/codec.proof.mkt", "proof"),
                ("src/codec.spec.mkt", "spec"),
                ("src/main.mkt", "module"),
                ("src/main.spec.mkt", "spec"),
            ]
        );
        assert_eq!(inv.files[0].digest, digest(DigestKind::Source, b"[package]\n"));
        assert_eq!(inv.tree, tree_digest(&inv.files));
        assert_eq!(snap.get("src/main.mkt"), Some(&b"mod codec;\nfn main() {}\n"[..]));
        // Without item lists, scripts are checked against their module only.
        let loose = Declared { items: None, ..declared() };
        assert_eq!(inventory(&snap, &loose).unwrap(), inv);
    }

    #[cfg(unix)]
    #[test]
    fn rejects_symlinks() {
        let s = package("symlink");
        fs::remove_file(s.0.join("src/codec.spec.mkt")).unwrap();
        std::os::unix::fs::symlink(s.0.join("src/main.spec.mkt"), s.0.join("src/codec.spec.mkt")).unwrap();
        assert_eq!(codes_of(scan(&s.0).unwrap_err()), vec![codes::SYMLINK]);

        let s = package("symlink-dir");
        let outside = Scratch::new("symlink-target");
        outside.write("encode.proof", "x");
        fs::remove_dir_all(s.0.join("proofs/codec")).unwrap();
        std::os::unix::fs::symlink(&outside.0, s.0.join("proofs/codec")).unwrap();
        assert_eq!(codes_of(scan(&s.0).unwrap_err()), vec![codes::SYMLINK]);

        let s = package("symlink-manifest");
        fs::remove_file(s.0.join("Kamotsu.toml")).unwrap();
        std::os::unix::fs::symlink(s.0.join("README.md"), s.0.join("Kamotsu.toml")).unwrap();
        assert_eq!(codes_of(scan(&s.0).unwrap_err()), vec![codes::SYMLINK]);
    }

    #[test]
    fn rejects_undeclared_companions_and_scripts() {
        let s = package("undeclared");
        s.write("src/extra.spec.mkt", "pub spec fn f() -> bool { true }\n");
        let snap = scan(&s.0).unwrap();
        assert_eq!(codes_of(inventory(&snap, &declared()).unwrap_err()), vec![codes::UNDECLARED_COMPANION]);

        let s = package("undeclared-module-file");
        s.write("src/extra.mkt", "fn f() {}\n");
        let snap = scan(&s.0).unwrap();
        assert_eq!(codes_of(inventory(&snap, &declared()).unwrap_err()), vec![codes::UNDECLARED_COMPANION]);

        let s = package("scripts");
        s.write("proofs/other/f.proof", "x");
        s.write("proofs/codec/decode.proof", "x");
        let snap = scan(&s.0).unwrap();
        let mut got = codes_of(inventory(&snap, &declared()).unwrap_err());
        got.sort();
        assert_eq!(got, vec![codes::SCRIPT_UNDECLARED_MODULE, codes::SCRIPT_UNDECLARED_ITEM]);

        let s = package("misplaced");
        s.write("proofs/encode.proof", "x");
        assert_eq!(codes_of(scan(&s.0).unwrap_err()), vec![codes::MISPLACED_SCRIPT]);

        // A declared module without its file.
        let s = package("missing");
        fs::remove_file(s.0.join("src/codec.mkt")).unwrap();
        let snap = scan(&s.0).unwrap();
        assert_eq!(codes_of(inventory(&snap, &declared()).unwrap_err()), vec![codes::MISSING_SOURCE]);

        // No manifest, no src/.
        let s = Scratch::new("empty");
        let mut got = codes_of(scan(&s.0).unwrap_err());
        got.sort();
        assert_eq!(got, vec![codes::MISSING_SOURCE, codes::MISSING_SOURCE]);
    }

    #[test]
    fn rejects_invalid_names() {
        let s = package("names");
        s.write("src/my-mod.mkt", "x");
        assert_eq!(codes_of(scan(&s.0).unwrap_err()), vec![codes::INVALID_NAME]);
        let s = package("names-upper-ext");
        s.write("src/other.MKT", "x");
        assert_eq!(codes_of(scan(&s.0).unwrap_err()), vec![codes::INVALID_NAME]);
        let s = package("names-unicode");
        s.write("src/caf\u{e9}.mkt", "x");
        assert_eq!(codes_of(scan(&s.0).unwrap_err()), vec![codes::INVALID_NAME]);
        let s = package("names-dir");
        fs::create_dir_all(s.0.join("src/sub.mkt")).unwrap();
        assert_eq!(codes_of(scan(&s.0).unwrap_err()), vec![codes::NOT_REGULAR]);
    }

    #[test]
    fn case_mismatch_and_collisions() {
        // A module declared `codec` whose file is `Codec.mkt`: never matched by a
        // case-insensitive open.
        let s = package("case");
        fs::remove_file(s.0.join("src/codec.mkt")).unwrap();
        s.write("src/Codec.mkt", "pub fn encode() {}\n");
        let snap = scan(&s.0).unwrap();
        let mut got = codes_of(inventory(&snap, &declared()).unwrap_err());
        got.sort();
        assert_eq!(got, vec![codes::MISSING_SOURCE, codes::CASE_COLLISION]);

        // Two paths that collide under case folding (as a case-sensitive file system can hold).
        let files = vec![
            ("Kamotsu.toml".to_string(), b"x".to_vec()),
            ("src/main.mkt".to_string(), b"x".to_vec()),
            ("src/codec.mkt".to_string(), b"x".to_vec()),
            ("src/Codec.mkt".to_string(), b"x".to_vec()),
        ];
        assert_eq!(codes_of(Snapshot::from_files(files, None).unwrap_err()), vec![codes::CASE_COLLISION]);

        // Declared modules that collide.
        let snap = Snapshot::from_files(vec![("Kamotsu.toml".into(), vec![]), ("src/main.mkt".into(), vec![])], None).unwrap();
        let d = Declared { modules: vec!["Codec".into(), "codec".into()], items: None };
        assert!(codes_of(inventory(&snap, &d).unwrap_err()).contains(&codes::INVALID_MODULE.to_string()));
    }

    #[test]
    fn rejects_paths_that_escape() {
        for bad in ["src/../x.mkt", "../src/main.mkt", "/src/main.mkt", "src//main.mkt", "src\\main.mkt", "./Kamotsu.toml"] {
            let files = vec![(bad.to_string(), b"x".to_vec())];
            assert_eq!(codes_of(Snapshot::from_files(files, None).unwrap_err()), vec![codes::PATH_ESCAPE], "{bad}");
        }
        let snap = Snapshot::from_files(vec![("Kamotsu.toml".into(), vec![]), ("src/main.mkt".into(), vec![])], None).unwrap();
        for bad in ["..", "../x", "a/b", "main", "", "1x"] {
            let d = Declared { modules: vec![bad.into()], items: None };
            assert_eq!(codes_of(inventory(&snap, &d).unwrap_err()), vec![codes::INVALID_MODULE], "{bad}");
        }
        let dup = Declared { modules: vec!["a".into(), "a".into()], items: None };
        assert!(codes_of(inventory(&snap, &dup).unwrap_err()).contains(&codes::INVALID_MODULE.to_string()));
        // Not a source path at all.
        let files = vec![("README.md".to_string(), b"x".to_vec())];
        assert_eq!(codes_of(Snapshot::from_files(files, None).unwrap_err()), vec![codes::INVALID_NAME]);
    }

    fn snap(files: &[(&str, &str)]) -> Snapshot {
        Snapshot::from_files(files.iter().map(|(p, b)| (p.to_string(), b.as_bytes().to_vec())), None).unwrap()
    }

    #[test]
    fn sharing_file_bytes_preserves_validation_and_lock_isolation() {
        let make = || snap(&[("Kamotsu.toml", "pkg"), ("src/main.mkt", "first")]).with_lock(b"old".to_vec());
        let original = make();
        let replaced = original.clone().with_lock(b"new".to_vec());
        assert!(Arc::ptr_eq(&original.files, &replaced.files));
        assert_eq!(original.lock(), Some(b"old".as_slice()));
        assert_eq!(replaced.lock(), Some(b"new".as_slice()));
        let first = inventory(&original, &Declared::default()).unwrap();
        assert_eq!(original, make(), "populating the digest must not affect equality");
        let inputs = || replaced.files().map(|(name, file)| (name.to_owned(), file.clone()));
        let linked = replaced.with_files(inputs()).unwrap();
        assert_eq!(linked, replaced);
        assert!(std::ptr::eq(original.get("src/main.mkt").unwrap(), linked.get("src/main.mkt").unwrap()));
        assert_eq!(inventory(&linked, &Declared::default()).unwrap(), first);
        let extra = |name: &str| (name.to_owned(), linked.files["src/main.mkt"].clone());
        for (path, code) in [("src/MAIN.mkt", codes::CASE_COLLISION), ("src/main.mkt", codes::INVALID_NAME), ("../escape", codes::PATH_ESCAPE)] {
            let err = replaced.with_files(inputs().chain([extra(path)])).unwrap_err();
            assert_eq!(codes_of(err), [code]);
        }
    }

    #[test]
    fn rescanning_after_a_same_length_edit_does_not_reuse_a_digest() {
        let dir = Scratch::new("rescan");
        dir.write("Kamotsu.toml", "pkg");
        dir.write("src/main.mkt", "first");
        let old = scan(&dir.0).unwrap();
        let before = inventory(&old, &Declared::default()).unwrap();
        dir.write("src/main.mkt", "other");
        let new = scan(&dir.0).unwrap();
        assert_ne!(inventory(&new, &Declared::default()).unwrap().tree, before.tree);
        assert_eq!(inventory(&old, &Declared::default()).unwrap(), before);
    }

    #[test]
    fn tree_digest_matches_the_complete_canonical_array() {
        let records = ["z", "a", "a", "x\n\"日本語"].into_iter().enumerate()
            .map(|(i, path)| SourceRecord {
                path: path.into(), role: Role::Module, digest: digest(DigestKind::Source, &[i as u8]),
            }).collect::<Vec<_>>();
        let mut sorted = records.clone();
        sorted.sort_by(|a, b| a.path.cmp(&b.path));
        let value = Value::Array(sorted.iter().map(SourceRecord::to_json).collect());
        let expected = digest(DigestKind::SourceTree, canon(&value).as_bytes());
        assert_eq!(tree_digest(&records), expected);
        assert_eq!(tree_digest(&sorted), expected);
        assert_eq!(tree_digest(&[]), digest(DigestKind::SourceTree, b"[]"));
    }

    #[test]
    fn source_reads_detect_shorter_and_longer_files() {
        let dir = Scratch::new("source-length");
        dir.write("file", "abc");
        for size in [2, 4, u64::MAX] {
            assert!(read_measured(&fs::File::open(dir.0.join("file")).unwrap(), size).is_err());
        }
        assert_eq!(read_regular(&fs::File::open(dir.0.join("file")).unwrap()).unwrap(), b"abc");
    }

    #[cfg(unix)]
    #[test]
    fn reads_stay_in_the_listed_directory_and_refuse_replaced_links() {
        use std::os::unix::fs::symlink;
        let dir = package("opened-dir");
        let root = Directory::package(&dir.0).unwrap();
        let src = root.child("src").unwrap();
        let mut errs = Vec::new();
        let entries = list(&src, "src", true, &mut errs);
        let main = entries.iter().find(|e| e.name == "main.mkt").unwrap();
        fs::rename(dir.0.join("src"), dir.0.join("old")).unwrap();
        dir.write("src/main.mkt", "replacement");
        let read = |errs: &mut Vec<_>| read_candidate(&src, main, "src/main.mkt", errs);
        assert_eq!(read(&mut errs).unwrap(), b"mod codec;\nfn main() {}\n");
        assert!(errs.is_empty());
        let original = dir.0.join("old/main.mkt");
        fs::remove_file(&original).unwrap();
        symlink("../src/main.mkt", &original).unwrap();
        assert!(read(&mut errs).is_none());
        assert_eq!(errs[0].code, codes::INVENTORY_IO);
        symlink("src", dir.0.join("alias")).unwrap();
        assert!(root.child("alias").is_err());
        assert!(root.child("..").is_err());
        assert!(src.open_file("../Kamotsu.toml").is_err());
    }

    #[test]
    fn tree_digest_changes_exactly_when_it_should() {
        let base: Vec<(&str, &str)> = vec![("Kamotsu.toml", "m"), ("src/main.mkt", "fn main() {}"), ("src/main.spec.mkt", "s")];
        let none = Declared::default();
        let t0 = inventory(&snap(&base), &none).unwrap().tree;
        // Same bytes, same digest; the lock and ignored files are not sources.
        let with_lock = snap(&base).with_lock(b"l".to_vec());
        assert_eq!(inventory(&with_lock, &none).unwrap().tree, t0);
        // One byte of one file.
        let mut b = base.clone();
        b[1].1 = "fn main() { }";
        assert_ne!(inventory(&snap(&b), &none).unwrap().tree, t0);
        // An added companion.
        let mut b = base.clone();
        b.push(("src/main.proof.mkt", ""));
        assert_ne!(inventory(&snap(&b), &none).unwrap().tree, t0);
        // An added policy file.
        let mut b = base.clone();
        b.push(("Kotowari.toml", ""));
        assert_ne!(inventory(&snap(&b), &none).unwrap().tree, t0);
        // The same bytes under another role (spec -> proof companion).
        let b: Vec<(&str, &str)> = vec![("Kamotsu.toml", "m"), ("src/main.mkt", "fn main() {}"), ("src/main.proof.mkt", "s")];
        assert_ne!(inventory(&snap(&b), &none).unwrap().tree, t0);
        // The record order given to `tree_digest` does not matter; list structure does.
        let inv = inventory(&snap(&base), &none).unwrap();
        let mut rev = inv.files.clone();
        rev.reverse();
        assert_eq!(tree_digest(&rev), inv.tree);
        assert_ne!(tree_digest(&inv.files[..2]), inv.tree);
    }

    fn input(m: &str, spec: &str, uses: &[&str]) -> InterfaceInput {
        InterfaceInput { module: m.into(), spec: spec.as_bytes().to_vec(), uses: uses.iter().map(|s| s.to_string()).collect() }
    }

    fn digests(inputs: &[InterfaceInput]) -> BTreeMap<String, Digest> {
        interface_digests(EDITION, inputs).unwrap().into_iter().map(|r| (r.module, r.digest)).collect()
    }

    #[test]
    fn interface_digests_change_exactly_when_they_should() {
        // main uses search; search uses sorting; util is independent.
        let base = vec![
            input("main", "use search::sorted;", &["search"]),
            input("search", "pub fn binary_search(..) requires sorted(data);", &["sorting", "search"]),
            input("sorting", "pub spec fn sorted(a: Seq<u32>) -> bool { … }", &[]),
            input("util", "pub spec fn id(x: int) -> int { x }", &[]),
        ];
        let d0 = digests(&base);
        assert_eq!(d0.keys().map(String::as_str).collect::<Vec<_>>(), vec!["main", "search", "sorting", "util"]);
        assert_eq!(d0, digests(&base));
        // Changing `sorted` changes everything specified in terms of it, and nothing else.
        let mut b = base.clone();
        b[2].spec = b"pub spec fn sorted(a: Seq<u32>) -> bool { true }".to_vec();
        let d1 = digests(&b);
        assert_ne!(d1["sorting"], d0["sorting"]);
        assert_ne!(d1["search"], d0["search"]);
        assert_ne!(d1["main"], d0["main"]);
        assert_eq!(d1["util"], d0["util"]);
        // Changing a user changes only that user (and its users).
        let mut b = base.clone();
        b[1].spec.push(b' ');
        let d2 = digests(&b);
        assert_eq!(d2["sorting"], d0["sorting"]);
        assert_ne!(d2["search"], d0["search"]);
        assert_ne!(d2["main"], d0["main"]);
        // The input order does not matter.
        let mut b = base.clone();
        b.reverse();
        assert_eq!(digests(&b), d0);
        // Dropping a dependency changes the user.
        let mut b = base.clone();
        b[0].uses.clear();
        assert_ne!(digests(&b)["main"], d0["main"]);
        // The digest is domain-separated from the source digest of the same bytes.
        assert_ne!(d0["util"], digest(DigestKind::Source, base[3].spec.as_slice()));
    }

    #[test]
    fn interface_digests_handle_deep_dependency_chains() {
        const COUNT: usize = 4096;
        let mut chain = Vec::with_capacity(COUNT);
        for i in 0..COUNT {
            let mut module = input(&format!("m{i:04}"), "", &[]);
            if i + 1 < COUNT {
                module.uses.insert(format!("m{:04}", i + 1));
            }
            chain.push(module);
        }
        let records = interface_digests(EDITION, &chain).unwrap();
        assert_eq!(records.len(), COUNT);
        assert_eq!(records[COUNT - 1..], interface_digests(EDITION, &chain[COUNT - 1..]).unwrap());
        assert_ne!(records[0].digest, records[COUNT - 1].digest);
    }

    #[test]
    fn interface_cycle_reports_only_the_repeated_path_in_order() {
        let modules = [
            input("d", "", &["b"]),
            input("c", "", &["c", "d"]),
            input("b", "", &["c", "d"]),
            input("a", "", &["b"]),
        ];
        let err = interface_digests(EDITION, &modules).unwrap_err();
        assert_eq!(err.code, codes::INTERFACE_CYCLE);
        assert_eq!(err.message, "spec files use each other in a cycle: b -> c -> d -> b");
    }

    #[test]
    fn interface_digest_errors() {
        let e = |inputs: &[InterfaceInput]| interface_digests(EDITION, inputs).unwrap_err().code;
        assert_eq!(e(&[input("a", "", &["b"]), input("b", "", &["a"])]), codes::INTERFACE_CYCLE);
        assert_eq!(e(&[input("a", "", &["b"]), input("b", "", &["c"]), input("c", "", &["a"])]), codes::INTERFACE_CYCLE);
        assert_eq!(e(&[input("a", "", &["nospec"])]), codes::INTERFACE_UNKNOWN_USE);
        assert_eq!(e(&[input("a", "", &[]), input("a", "", &[])]), codes::INTERFACE_DUPLICATE);
        assert_eq!(e(&[input("../a", "", &[])]), codes::INTERFACE_INVALID);
        assert_eq!(interface_digests("2026", &[]).unwrap_err().code, codes::INTERFACE_INVALID);
        assert!(interface_digests(EDITION, &[]).unwrap().is_empty());
    }

    #[test]
    fn snapshots_reject_duplicate_sources_and_misplaced_proofs() {
        let main = ("src/main.mkt".to_owned(), b"fn main() {}".to_vec());
        for (path, code) in [
            ("src/main.mkt", codes::INVALID_NAME),
            ("proofs/bad-module/f.proof", codes::INVALID_NAME),
            ("proofs/main/bad-item.proof", codes::INVALID_NAME),
            ("proofs/f.proof", codes::MISPLACED_SCRIPT),
        ] {
            let files = vec![main.clone(), (path.to_owned(), vec![])];
            assert_eq!(codes_of(Snapshot::from_files(files, None).unwrap_err()), [code], "{path}");
        }
    }

    #[test]
    fn scanning_distinguishes_missing_roots_non_directories_and_wrong_extensions() {
        let s = package("root-kinds");
        assert_eq!(codes_of(scan(&s.0.join("missing")).unwrap_err()), [codes::INVENTORY_IO]);
        assert_eq!(codes_of(scan(&s.0.join("Kamotsu.toml")).unwrap_err()), [codes::NOT_REGULAR]);
        s.write("src/extra.MKT", "");
        s.write("proofs/codec/extra.PROOF", "");
        assert_eq!(codes_of(scan(&s.0).unwrap_err()), [codes::INVALID_NAME, codes::INVALID_NAME]);
    }
}
