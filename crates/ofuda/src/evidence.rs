//! The evidence bundle `<name>.evidence/` that accompanies an Ofuda (`kotowari/05-toolchain.md`
//! §6.2): a directory holding one regular file per distinct selected evidence digest, named by
//! the digest's 64 lower-case hex digits, containing the evidence object's canonical bytes
//! (appendix A2).
//!
//! Reading verifies every file's bytes against its name (kind `evidence`) and rejects anything
//! else in the directory: other names, subdirectories, symbolic links, hidden files. The
//! bundle must hold exactly the evidence the Ofuda references ([`EvidenceBundle::check_against`]).
//! The evidence objects themselves are hostile input that only Saniwa decodes; this module
//! neither parses nor trusts them.

use crate::codes;
use crate::ofuda::Ofuda;
use crate::into_diagnostics;
use makoto_base::{digest, Diagnostic, Diagnostics, Digest, DigestKind, Span};
#[cfg(unix)]
use rustix::fs::{open, openat, statat, AtFlags, Dir, FileType, Mode, OFlags};
use std::collections::{BTreeMap, BTreeSet};
use std::ffi::{OsStr, OsString};
use std::fs;
use std::io::{self, Read, Write};
use std::path::Path;

/// Evidence objects by digest.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct EvidenceBundle {
    objects: BTreeMap<Digest, Vec<u8>>,
}

fn dummy(code: &str, msg: impl Into<String>) -> Diagnostic {
    Diagnostic::error(code, Span::DUMMY, msg)
}

fn list_error(e: io::Error) -> Diagnostic {
    dummy(codes::BUNDLE_IO, format!("cannot list the evidence bundle: {e}"))
}

#[cfg(unix)]
fn open_error(path: &Path, e: io::Error) -> Diagnostic {
    // Inspect the path only for diagnostics. An existing directory that
    // cannot be listed is a bundle I/O error.
    match fs::symlink_metadata(path) {
        Ok(m) if m.is_symlink() => dummy(codes::BUNDLE_NOT_DIR, "the evidence bundle is a symbolic link"),
        Ok(m) if !m.is_dir() => dummy(codes::BUNDLE_NOT_DIR, "the evidence bundle is not a directory"),
        Ok(_) => list_error(e),
        Err(e) => dummy(codes::BUNDLE_NOT_DIR, format!("cannot open the evidence bundle: {e}")),
    }
}

/// Keep enumeration and object I/O on the same directory. Unix opens children
/// relative to this descriptor. Windows holds the path against renames.
struct BundleDir {
    #[cfg(unix)]
    handle: fs::File,
    #[cfg(windows)]
    handle: makoto_base::windows_fs::Directory,
}

impl BundleDir {
    fn open(path: &Path) -> io::Result<Self> {
        #[cfg(unix)]
        let handle = open(
            path,
            OFlags::RDONLY | OFlags::DIRECTORY | OFlags::CLOEXEC | OFlags::NOFOLLOW,
            Mode::empty(),
        )?.into();
        #[cfg(windows)]
        let handle = makoto_base::windows_fs::Directory::open(path)?;
        Ok(Self { handle })
    }

    fn for_read(path: &Path) -> Result<Self, Diagnostics> {
        Self::open(path).map_err(|e| {
            #[cfg(unix)]
            let error = open_error(path, e);
            #[cfg(windows)]
            let error = dummy(codes::BUNDLE_NOT_DIR, format!("cannot open evidence directory: {e}"));
            into_diagnostics(vec![error])
        })
    }

    #[cfg(unix)]
    fn entries(&self) -> io::Result<impl Iterator<Item = io::Result<(OsString, bool)>> + '_> {
        use std::os::unix::ffi::OsStrExt;
        Ok(Dir::read_from(&self.handle)?.filter_map(move |entry| {
            let entry = match entry {
                Ok(entry) => entry,
                Err(e) => return Some(Err(e.into())),
            };
            let name = entry.file_name();
            if matches!(name.to_bytes(), b"." | b"..") {
                return None;
            }
            // Some filesystems and platforms do not supply a type in dirent.
            #[cfg(any(target_os = "linux", target_os = "macos"))]
            let kind = entry.file_type();
            #[cfg(not(any(target_os = "linux", target_os = "macos")))]
            let kind = FileType::Unknown;
            let regular = match kind {
                FileType::Unknown => statat(&self.handle, name, AtFlags::SYMLINK_NOFOLLOW)
                    .map(|s| FileType::from_raw_mode(s.st_mode) == FileType::RegularFile)
                    .map_err(io::Error::from),
                kind => Ok(kind == FileType::RegularFile),
            };
            Some(regular.map(|file| (OsStr::from_bytes(name.to_bytes()).to_owned(), file)))
        }))
    }

    #[cfg(windows)]
    fn entries(&self) -> io::Result<impl Iterator<Item = io::Result<(OsString, bool)>>> {
        Ok(fs::read_dir(self.handle.path())?.map(|entry| {
            let entry = entry?;
            Ok((entry.file_name(), entry.file_type()?.is_file()))
        }))
    }

    fn open_file(&self, name: &str) -> io::Result<fs::File> {
        #[cfg(unix)]
        {
            let flags = OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK
                | OFlags::CLOEXEC | OFlags::NOCTTY;
            Ok(fs::File::from(openat(&self.handle, name, flags, Mode::empty())?))
        }
        #[cfg(windows)]
        makoto_base::windows_fs::regular(&self.handle.path().join(name))
    }

    fn create_file(&self, name: &str) -> io::Result<fs::File> {
        #[cfg(unix)]
        {
            let flags = OFlags::WRONLY | OFlags::CREATE | OFlags::EXCL | OFlags::CLOEXEC | OFlags::NOFOLLOW;
            Ok(fs::File::from(openat(&self.handle, name, flags, Mode::from_raw_mode(0o666))?))
        }
        #[cfg(windows)]
        fs::File::create_new(self.handle.path().join(name))
    }
}

fn entry_digest(raw: &OsStr, regular: bool) -> Result<Digest, Diagnostic> {
    let shown = raw.to_string_lossy();
    let name = raw.to_str().filter(|n| {
        n.len() == 64 && n.bytes().all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c))
    }).and_then(|n| format!("sha256:{n}").parse().ok()).ok_or_else(|| {
        dummy(codes::BUNDLE_UNEXPECTED, format!("`{shown}` in the evidence bundle is not named by an evidence digest"))
    })?;
    if !regular {
        return Err(dummy(codes::BUNDLE_UNEXPECTED, format!("`{shown}` in the evidence bundle is not a regular file")));
    }
    Ok(name)
}

fn read_object(dir: &BundleDir, name: Digest, max_bytes: Option<usize>) -> Result<Vec<u8>, Diagnostic> {
    let shown = name.to_hex();
    let read_error = |e| dummy(codes::BUNDLE_IO, format!("cannot read evidence file `{shown}`: {e}"));
    let mut file = dir.open_file(&shown).map_err(read_error)?;
    let metadata = file.metadata().map_err(read_error)?;
    if !metadata.is_file() {
        return Err(dummy(codes::BUNDLE_UNEXPECTED, format!("`{shown}` in the evidence bundle is not a regular file")));
    }
    let bytes = if let Some(limit) = max_bytes {
        let too_large = || dummy(codes::BUNDLE_UNEXPECTED, format!("evidence file `{shown}` exceeds the profile limit of {limit} bytes"));
        if metadata.len() > limit as u64 {
            return Err(too_large());
        }
        // A concurrent writer could grow the object after the metadata check.
        let mut bytes = Vec::with_capacity(metadata.len().min(64 * 1024) as usize);
        file.take((limit as u64).saturating_add(1)).read_to_end(&mut bytes).map_err(read_error)?;
        if bytes.len() > limit {
            return Err(too_large());
        }
        bytes
    } else {
        let mut bytes = Vec::new();
        file.read_to_end(&mut bytes).map_err(read_error)?;
        bytes
    };
    let actual = digest(DigestKind::Evidence, &bytes);
    if actual != name {
        return Err(dummy(codes::BUNDLE_DIGEST, format!("evidence file `{shown}` has digest {actual}, not its name")));
    }
    Ok(bytes)
}

impl EvidenceBundle {
    pub fn new() -> EvidenceBundle {
        EvidenceBundle::default()
    }

    /// Add an evidence object; returns its digest (kind `evidence` over `bytes`). Adding the
    /// same bytes twice keeps one copy.
    pub fn insert(&mut self, bytes: Vec<u8>) -> Digest {
        let d = digest(DigestKind::Evidence, &bytes);
        self.objects.insert(d, bytes);
        d
    }

    pub fn get(&self, d: &Digest) -> Option<&[u8]> {
        self.objects.get(d).map(Vec::as_slice)
    }

    /// The digests, ascending.
    pub fn digests(&self) -> impl Iterator<Item = &Digest> {
        self.objects.keys()
    }

    pub fn len(&self) -> usize {
        self.objects.len()
    }

    pub fn is_empty(&self) -> bool {
        self.objects.is_empty()
    }

    /// Read a bundle directory strictly.
    pub fn read(dir: &Path) -> Result<EvidenceBundle, Diagnostics> {
        let one = |d| into_diagnostics(vec![d]);
        let dir = BundleDir::for_read(dir)?;
        let mut errs = Vec::new();
        let mut entries = Vec::new();
        for entry in dir.entries().map_err(|e| one(list_error(e)))? {
            match entry {
                Ok(x) => entries.push(x),
                Err(e) => errs.push(list_error(e)),
            }
        }
        entries.sort_by(|a, b| a.0.cmp(&b.0));
        let mut objects = BTreeMap::new();
        for (raw, regular) in entries {
            match entry_digest(&raw, regular).and_then(|name| read_object(&dir, name, None).map(|bytes| (name, bytes))) {
                Ok((name, bytes)) => { objects.insert(name, bytes); }
                Err(d) => errs.push(d),
            }
        }
        if errs.is_empty() { Ok(EvidenceBundle { objects }) } else { Err(into_diagnostics(errs)) }
    }

    /// Check the directory against the selected evidence before opening any payload.
    /// Each selected object is read through the profile's byte limit.
    pub fn read_selected(dir: &Path, ofuda: &Ofuda, max_bytes: usize) -> Result<EvidenceBundle, Diagnostics> {
        let one = |d| into_diagnostics(vec![d]);
        let dir = BundleDir::for_read(dir)?;
        let mut selected: BTreeMap<Digest, bool> = ofuda.obligations.iter()
            .filter_map(|o| o.evidence.map(|d| (d, false))).collect();
        for entry in dir.entries().map_err(|e| one(list_error(e)))? {
            let (raw, regular) = entry.map_err(|e| one(list_error(e)))?;
            let name = entry_digest(&raw, regular).map_err(one)?;
            let Some(seen) = selected.get_mut(&name) else {
                return Err(one(dummy(codes::BUNDLE_UNREFERENCED, format!("the evidence bundle holds {name}, which the Ofuda does not reference"))));
            };
            if *seen {
                return Err(one(dummy(codes::BUNDLE_UNEXPECTED, format!("duplicate directory entry for {name}"))));
            }
            *seen = true;
        }
        let missing: Vec<_> = selected.iter().filter(|(_, seen)| !**seen)
            .map(|(d, _)| dummy(codes::BUNDLE_MISSING, format!("the evidence bundle has no object {d}"))).collect();
        if !missing.is_empty() {
            return Err(into_diagnostics(missing));
        }
        let mut objects = BTreeMap::new();
        for name in selected.into_keys() {
            let bytes = read_object(&dir, name, Some(max_bytes)).map_err(one)?;
            objects.insert(name, bytes);
        }
        Ok(EvidenceBundle { objects })
    }

    /// Write the bundle as a new directory `dir`, which must not exist yet. (Atomic
    /// publication of a release is the caller's: write into a staging directory.)
    pub fn write(&self, dir: &Path) -> Result<(), Diagnostic> {
        if fs::symlink_metadata(dir).is_ok() {
            return Err(dummy(codes::BUNDLE_NOT_DIR, format!("`{}` already exists", dir.display())));
        }
        fs::create_dir(dir).map_err(|e| dummy(codes::BUNDLE_IO, format!("cannot create the evidence bundle: {e}")))?;
        let dir = BundleDir::open(dir)
            .map_err(|e| dummy(codes::BUNDLE_IO, format!("cannot open evidence directory: {e}")))?;
        for (d, bytes) in &self.objects {
            dir.create_file(&d.to_hex()).and_then(|mut f| f.write_all(bytes))
                .map_err(|e| dummy(codes::BUNDLE_IO, format!("cannot write evidence {d}: {e}")))?;
        }
        Ok(())
    }

    /// Check that the bundle holds exactly the evidence the Ofuda references: every
    /// `obligations[].evidence` digest has its object, and there is no other object.
    pub fn check_against(&self, ofuda: &Ofuda) -> Vec<Diagnostic> {
        let referenced: BTreeSet<Digest> = ofuda.obligations.iter().filter_map(|o| o.evidence).collect();
        let mut out = Vec::new();
        for d in &referenced {
            if !self.objects.contains_key(d) {
                out.push(dummy(codes::BUNDLE_MISSING, format!("the evidence bundle has no object {d}")));
            }
        }
        for d in self.objects.keys() {
            if !referenced.contains(d) {
                out.push(dummy(codes::BUNDLE_UNREFERENCED, format!("the evidence bundle holds {d}, which the Ofuda does not reference")));
            }
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testutil::{sample_bundle, sample_ofuda};
    use std::path::PathBuf;

    struct Scratch(PathBuf);

    impl Scratch {
        fn new(name: &str) -> Scratch {
            let dir = std::env::temp_dir().join(format!("ofuda-evidence-{}-{name}", std::process::id()));
            let _ = fs::remove_dir_all(&dir);
            fs::create_dir_all(&dir).unwrap();
            Scratch(dir)
        }
    }

    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn codes_of(d: Diagnostics) -> Vec<String> {
        d.iter().map(|d| d.code.clone()).collect()
    }

    #[test]
    fn write_read_round_trip_and_reference_check() {
        let s = Scratch::new("round-trip");
        let bundle = sample_bundle();
        let dir = s.0.join("ledger.evidence");
        bundle.write(&dir).unwrap();
        let back = EvidenceBundle::read(&dir).unwrap();
        assert_eq!(back, bundle);
        assert!(back.check_against(&sample_ofuda()).is_empty());
        // Writing over an existing bundle is refused.
        assert_eq!(bundle.write(&dir).unwrap_err().code, codes::BUNDLE_NOT_DIR);
        // Missing and unreferenced objects.
        let mut fewer = EvidenceBundle::new();
        fewer.insert(b"{\"other\":1}".to_vec());
        let got: Vec<String> = fewer.check_against(&sample_ofuda()).iter().map(|d| d.code.clone()).collect();
        assert!(got.contains(&codes::BUNDLE_MISSING.to_string()) && got.contains(&codes::BUNDLE_UNREFERENCED.to_string()));
    }

    #[cfg(unix)]
    #[test]
    fn distinguishes_unreadable_directories_from_invalid_bundle_paths() {
        let s = Scratch::new("open-error");
        let denied = || io::Error::from(io::ErrorKind::PermissionDenied);
        assert_eq!(open_error(&s.0, denied()).code, codes::BUNDLE_IO);
        let path = s.0.join("regular");
        fs::write(&path, b"file").unwrap();
        assert_eq!(codes_of(EvidenceBundle::read(&path).unwrap_err()), vec![codes::BUNDLE_NOT_DIR]);
    }

    #[cfg(unix)]
    #[test]
    fn object_io_stays_with_the_directory_that_was_listed() {
        let s = Scratch::new("directory-handle");
        let path = s.0.join("sample.evidence");
        let moved = s.0.join("moved");
        let bundle = sample_bundle();
        bundle.write(&path).unwrap();
        let dir = BundleDir::open(&path).unwrap();
        let first = *bundle.digests().next().unwrap();
        assert_eq!(dir.entries().unwrap().count(), bundle.len());
        fs::rename(&path, &moved).unwrap();
        fs::create_dir(&path).unwrap();
        fs::write(path.join(first.to_hex()), b"other").unwrap();
        assert_eq!(read_object(&dir, first, Some(1024)).unwrap(), bundle.get(&first).unwrap());
        let other = digest(DigestKind::Evidence, b"second").to_hex();
        dir.create_file(&other).unwrap().write_all(b"second").unwrap();
        assert_eq!(fs::read(moved.join(&other)).unwrap(), b"second");
        assert!(!path.join(&other).exists());
    }

    #[test]
    fn bounded_read_accepts_the_exact_limit_and_denies_larger_objects() {
        let s = Scratch::new("bounded");
        let dir = s.0.join("sample.evidence");
        let bundle = sample_bundle();
        let ofuda = sample_ofuda();
        bundle.write(&dir).unwrap();
        let limit = bundle.objects.values().map(Vec::len).max().unwrap();
        assert_eq!(EvidenceBundle::read_selected(&dir, &ofuda, limit).unwrap(), bundle);
        let errors = EvidenceBundle::read_selected(&dir, &ofuda, limit - 1).unwrap_err();
        assert_eq!(errors.iter().next().unwrap().code, codes::BUNDLE_UNEXPECTED);
        assert!(errors.iter().next().unwrap().message.contains("exceeds the profile limit"));
    }

    #[test]
    fn checks_selected_names_before_loading_the_selected_payloads() {
        let s = Scratch::new("selection");
        let dir = s.0.join("sample.evidence");
        let mut bundle = sample_bundle();
        let ofuda = sample_ofuda();
        let selected = *bundle.digests().next().unwrap();
        let extra = bundle.insert(b"extra".to_vec());
        bundle.write(&dir).unwrap();
        fs::write(dir.join(selected.to_hex()), b"different contents").unwrap();
        // Even a zero size limit is checked only after selection.
        let read = || EvidenceBundle::read_selected(&dir, &ofuda, 0).unwrap_err();
        assert_eq!(codes_of(read()), vec![codes::BUNDLE_UNREFERENCED]);
        fs::remove_file(dir.join(extra.to_hex())).unwrap();
        fs::remove_file(dir.join(selected.to_hex())).unwrap();
        assert_eq!(codes_of(read()), vec![codes::BUNDLE_MISSING]);
        fs::write(dir.join(selected.to_hex()), b"").unwrap();
        let errors = EvidenceBundle::read_selected(&dir, &ofuda, 1024).unwrap_err();
        assert_eq!(codes_of(errors), vec![codes::BUNDLE_DIGEST]);
    }

    #[test]
    fn rejects_anything_else() {
        let s = Scratch::new("strict");
        let dir = s.0.join("x.evidence");
        sample_bundle().write(&dir).unwrap();
        let first = sample_bundle().digests().next().unwrap().to_hex();

        // A tampered object.
        fs::write(dir.join(&first), b"tampered").unwrap();
        assert_eq!(codes_of(EvidenceBundle::read(&dir).unwrap_err()), vec![codes::BUNDLE_DIGEST]);
        fs::remove_dir_all(&dir).unwrap();

        for (what, make) in [
            ("hidden", Box::new(|d: &Path| fs::write(d.join(".DS_Store"), b"x").unwrap()) as Box<dyn Fn(&Path)>),
            ("upper", Box::new(|d: &Path| fs::write(d.join("A".repeat(64)), b"x").unwrap())),
            ("prefixed", Box::new(|d: &Path| fs::write(d.join(format!("sha256:{}", "0".repeat(64))), b"x").unwrap())),
            ("subdir", Box::new(|d: &Path| fs::create_dir(d.join("0".repeat(64))).unwrap())),
        ] {
            sample_bundle().write(&dir).unwrap();
            make(&dir);
            assert_eq!(codes_of(EvidenceBundle::read(&dir).unwrap_err()), vec![codes::BUNDLE_UNEXPECTED], "{what}");
            fs::remove_dir_all(&dir).unwrap();
        }

        #[cfg(unix)]
        {
            sample_bundle().write(&dir).unwrap();
            let target = s.0.join("elsewhere");
            fs::write(&target, b"x").unwrap();
            let name = digest(DigestKind::Evidence, b"x").to_hex();
            std::os::unix::fs::symlink(&target, dir.join(name)).unwrap();
            assert_eq!(codes_of(EvidenceBundle::read(&dir).unwrap_err()), vec![codes::BUNDLE_UNEXPECTED]);
            let link = s.0.join("link.evidence");
            std::os::unix::fs::symlink(&dir, &link).unwrap();
            assert_eq!(codes_of(EvidenceBundle::read(&link).unwrap_err()), vec![codes::BUNDLE_NOT_DIR]);
        }
        assert_eq!(codes_of(EvidenceBundle::read(&s.0.join("absent")).unwrap_err()), vec![codes::BUNDLE_NOT_DIR]);
    }
}
