//! Immutable storage for an oriented certificate and its exact set of evidence objects.
use super::proof::Phase;
use crate::{native::WorkDir, native_proof};
use makoto_base::{digest, from_canonical, to_canonical, Digest, DigestKind};
#[cfg(unix)]
use rustix::fs::{open, Mode, OFlags};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};

pub(super) const SCHEMA: &str = "makoto.compat-certificate.v1";
// At roughly 200 bytes per goal row, 8 MiB leaves room for around 40,000 rows.
const MAX_RECORD_BYTES: usize = 8 * 1024 * 1024;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Record {
    pub schema: String,
    pub checker: String,
    pub from: Value,
    pub to: Value,
    pub baseline: Digest,
    pub toolchain: Value,
    pub verdict: String,
    pub added_modules: Vec<(String, String)>,
    pub narrowed: BTreeSet<String>,
    pub bases: BTreeMap<String, Digest>,
    pub goals: Vec<Row>,
    #[serde(rename = "break")]
    pub finding: Value,
}

pub(super) type Row = (String, String, Digest, Digest);

#[derive(Default, PartialEq, Eq)]
pub(super) struct Evidence {
    pub rows: Vec<Row>,
    pub objects: BTreeMap<Digest, Vec<u8>>,
}

impl Evidence {
    pub fn append(&mut self, phase: &str, p: &Phase, i: usize, bytes: Vec<u8>) {
        let ev = digest(DigestKind::Evidence, &bytes);
        let goal = &p.generated.bundle.goal_names[i];
        self.rows.push((phase.to_owned(), goal.id.clone(), goal.digest, ev));
        self.objects.entry(ev).or_insert(bytes);
    }
}

pub(super) struct Certificate {
    pub record: Record,
    pub objects: BTreeMap<Digest, Vec<u8>>,
}

fn regular(path: &Path, limit: usize) -> Result<Vec<u8>, String> {
    let err = |e: std::io::Error| format!("{}: {e}", path.display());
    if !fs::symlink_metadata(path).map_err(err)?.is_file() {
        return Err(format!("{} is not a regular file", path.display()));
    }
    #[cfg(unix)]
    let flags = OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC;
    #[cfg(windows)]
    let file = crate::windows_fs::regular(path).map_err(err)?;
    #[cfg(unix)]
    let file = fs::File::from(open(path, flags, Mode::empty()).map_err(|e| err(e.into()))?);
    let meta = file.metadata().map_err(err)?;
    if !meta.is_file() { return Err(format!("{} is not a regular file", path.display())); }
    let oversized = || format!("{} exceeds the {limit}-byte limit", path.display());
    if meta.len() > limit as u64 { return Err(oversized()); }
    let mut bytes = Vec::new();
    file.take(limit as u64 + 1).read_to_end(&mut bytes).map_err(err)?;
    if bytes.len() > limit { return Err(oversized()); }
    Ok(bytes)
}

fn directory(path: &Path) -> Result<(), String> {
    #[cfg(windows)]
    crate::windows_fs::Directory::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
    if !fs::symlink_metadata(path).map_err(|e| format!("{}: {e}", path.display()))?.is_dir() {
        return Err(format!("{} is not a directory", path.display()));
    }
    Ok(())
}

pub(super) fn pair_dir(root: &Path, old: Digest, new: Digest) -> PathBuf {
    root.join(old.to_hex()).join(new.to_hex())
}

impl Certificate {
    pub fn id(&self) -> Digest {
        let bytes = to_canonical(&json!([SCHEMA, self.record])).expect("canonical certificate fields");
        digest(DigestKind::Source, bytes.as_bytes())
    }

    pub fn read(path: &Path, old: Digest, new: Digest) -> Result<Self, String> {
        if path.file_name().is_none_or(|s| s != "record.json") {
            return Err("expected a certificate record.json".into());
        }
        // Accept a relative record.json from inside its directory. Resolve dot components
        // before checking names, but never follow a symlink in place of a certificate.
        let absolute = std::path::absolute(path).map_err(|e| e.to_string())?;
        let dir = absolute.parent().ok_or("missing certificate directory")?;
        directory(dir)?;
        let actual = dir.canonicalize().map_err(|e| e.to_string())?;
        let pair = actual.parent().ok_or("missing oriented pair")?;
        let from = pair.parent().ok_or("missing OLD directory")?;
        directory(pair)?;
        directory(from)?;
        if pair.file_name() != Some(new.to_hex().as_ref()) || from.file_name() != Some(old.to_hex().as_ref()) {
            return Err("directory names do not match the requested orientation".into());
        }
        let bytes = regular(&absolute, MAX_RECORD_BYTES)?;
        let source = std::str::from_utf8(&bytes).map_err(|e| e.to_string())?;
        let value = from_canonical(source).map_err(|e| e.to_string())?;
        let record: Record = serde_json::from_value(value.clone()).map_err(|e| e.to_string())?;
        if json!(record) != value {
            return Err("noncanonical certificate fields".into());
        }
        let mut cert = Self { record, objects: BTreeMap::new() };
        if actual.file_name() != Some(cert.id().to_hex().as_ref()) {
            return Err("record digest differs from its directory".into());
        }
        for entry in fs::read_dir(dir).map_err(|e| e.to_string())? {
            let name = entry.map_err(|e| e.to_string())?.file_name();
            if name != "record.json" && name != "evidence" { return Err("extra certificate directory entry".into()); }
        }
        let evidence = dir.join("evidence");
        directory(&evidence)?;
        let mut expected: BTreeSet<_> = cert.record.goals.iter().map(|r| r.3).collect();
        for entry in fs::read_dir(&evidence).map_err(|e| e.to_string())? {
            let entry = entry.map_err(|e| e.to_string())?;
            let name = entry.file_name();
            let id = format!("sha256:{}", name.to_str().ok_or("invalid evidence name")?)
                .parse::<Digest>().map_err(|e| e.to_string())?;
            if !expected.remove(&id) { return Err("unreferenced or duplicate evidence".into()); }
            let bytes = regular(&entry.path(), native_proof::MAX_EVIDENCE_BYTES)?;
            if digest(DigestKind::Evidence, &bytes) != id { return Err("evidence digest differs from its name".into()); }
            cert.objects.insert(id, bytes);
        }
        if !expected.is_empty() { return Err("missing evidence".into()); }
        Ok(cert)
    }

    pub fn publish(&self, root: &Path, old: Digest, new: Digest) -> Result<(), String> {
        let bytes = to_canonical(&json!(self.record)).map_err(|e| e.to_string())?;
        if bytes.len() > MAX_RECORD_BYTES {
            return Err(format!("record.json exceeds the {MAX_RECORD_BYTES}-byte limit"));
        }
        let from = root.join(old.to_hex());
        fs::create_dir_all(&from).map_err(|e| e.to_string())?;
        directory(&from)?;
        let pair = from.join(new.to_hex());
        fs::create_dir_all(&pair).map_err(|e| e.to_string())?;
        directory(&pair)?;
        let dest = pair.join(self.id().to_hex());
        // Stage outside the pair directory so previews never see partial certificates.
        let stage = WorkDir::create(root).map_err(|e| e.to_string())?;
        let evidence = stage.path().join("evidence");
        fs::create_dir(&evidence).map_err(|e| e.to_string())?;
        for (id, bytes) in &self.objects {
            fs::write(evidence.join(id.to_hex()), bytes).map_err(|e| e.to_string())?;
        }
        fs::write(stage.path().join("record.json"), bytes).map_err(|e| e.to_string())?;
        match fs::rename(stage.path(), &dest) {
            Ok(()) => Ok(()),
            Err(_) if dest.is_dir() => {
                let conflict = format!("conflicting contents at certificate digest {}. Remove that directory and retry",
                    dest.display());
                let existing = Self::read(&dest.join("record.json"), old, new)
                    .map_err(|e| format!("{e}. {conflict}"))?;
                if existing.record == self.record && existing.objects == self.objects { Ok(()) }
                else { Err(conflict) }
            }
            Err(e) => Err(e.to_string()),
        }
    }
}
