//! Advisory native witness store. A lease covers one producer key, from lookup through
//! checked publication. No package path, timestamp or cached verdict enters a proof.
mod content;

pub(crate) use content::Keys;
use crate::native_proof;
use crate::prove::{Generated, Outcome};
use crate::report::Reporter;
use makoto_base::Digest;
#[cfg(unix)]
use rustix::fs::{open, openat, renameat, statat, unlinkat, AtFlags, FileType, Mode, OFlags};
use serde::{Deserialize, Serialize};
use serde_json::json;
use std::collections::BTreeMap;
use std::fs::{self, File};
use std::io::{self, Read, Write};
#[cfg(unix)]
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub(crate) enum CacheStatus {
    Hit,
    Miss,
    Rejected,
    Disabled,
    Unavailable,
}

/// Observations of actual search, replay, and I/O for one regenerated obligation.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub(crate) struct WitnessUse {
    pub key: Digest,
    pub status: CacheStatus,
    pub searched: bool,
    pub replays: usize,
    pub stored: bool,
    pub bytes_read: usize,
    pub bytes_written: usize,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub(crate) struct WitnessRun {
    pub directory: Option<PathBuf>,
    pub goals: BTreeMap<String, WitnessUse>,
    /// The native profile the goals were searched under (A3 §5: version 4 for rules
    /// version 2).
    #[serde(default = "default_profile")]
    pub profile: String,
}

fn default_profile() -> String {
    native_proof::PROFILE.into()
}

impl WitnessRun {
    pub fn report(&self, reporter: &Reporter, package: &str) {
        let goals = self.goals.values();
        let searches = goals.clone().filter(|g| g.searched).count();
        let replays = goals.clone().map(|g| g.replays).sum::<usize>();
        let cache_hits = goals
            .clone()
            .filter(|g| g.status == CacheStatus::Hit)
            .count();
        let rejected = goals
            .clone()
            .filter(|g| g.status == CacheStatus::Rejected)
            .count();
        let bytes_read = goals.clone().map(|g| g.bytes_read).sum::<usize>();
        let bytes_written = goals.map(|g| g.bytes_written).sum::<usize>();
        reporter.status("Kamotsu", format!(
            "native witnesses for {package}: {searches} searches, {replays} replays, {cache_hits} cache hits, {rejected} rejected candidates"
        ));
        reporter.record(
            "witness-cache",
            json!({
                "package": package, "profile": self.profile,
                "searches": searches, "replays": replays, "cache_hits": cache_hits,
                "rejected": rejected, "bytes_read": bytes_read, "bytes_written": bytes_written,
            }),
        );
    }

    pub fn trim_after_writes(&self) {
        if let Some(dir) = &self.directory {
            if self.goals.values().any(|g| g.stored) && trim_due(dir, SystemTime::now()) {
                trim(dir, budget_setting().0);
            }
        }
    }
}

/// The byte budget above which published witnesses are reclaimed, and its origin.
pub(crate) fn budget_setting() -> (u64, &'static str) {
    match std::env::var("KAMOTSU_WITNESS_CACHE_BYTES").ok().and_then(|s| s.parse::<u64>().ok()) {
        Some(bytes) => (bytes, "KAMOTSU_WITNESS_CACHE_BYTES"),
        None => (256 << 20, "default"),
    }
}

/// The default shared witness root and the variable that located it.
pub(crate) fn default_root_setting() -> (Option<PathBuf>, &'static str) {
    let absolute = |name| std::env::var_os(name).map(PathBuf::from).filter(|p| p.is_absolute());
    if let Some(cache) = absolute("XDG_CACHE_HOME") {
        (Some(cache.join("kamotsu")), "XDG_CACHE_HOME")
    } else if let Some(home) = absolute("HOME") {
        (Some(home.join(".cache/kamotsu")), "HOME")
    } else {
        #[cfg(windows)]
        if let Some(local) = absolute("LOCALAPPDATA") {
            return (Some(local.join("kamotsu")), "LOCALAPPDATA");
        }
        (None, "unavailable: no absolute user cache or home directory")
    }
}

/// The witness store below a cache root, without creating it.
pub(crate) fn store_path(root: &Path) -> PathBuf {
    root.join("witnesses/v2")
}

pub(crate) fn directory(root: &Path) -> PathBuf {
    let dir = store_path(root);
    // Resolve the same store identity on its first write and on later reads, even
    // when an ancestor is a symlink (for instance /tmp on macOS).
    let _ = fs::create_dir_all(&dir);
    fs::canonicalize(&dir)
        .or_else(|_| std::path::absolute(&dir))
        .unwrap_or(dir)
}

/// The directory inode is the per-object lock. GC may unlink an idle directory, so a
/// waiting producer checks that it acquired the inode which is still at this path.
struct Slot {
    #[cfg(windows)]
    directory: Option<crate::windows_fs::Directory>,
    path: PathBuf,
    _lease: File,
}

#[cfg(unix)]
fn open_key_dir(path: &Path) -> io::Result<File> {
    Ok(File::from(open(
        path,
        OFlags::RDONLY | OFlags::DIRECTORY | OFlags::CLOEXEC | OFlags::NOFOLLOW,
        Mode::empty(),
    )?))
}

impl Slot {
    #[cfg(unix)]
    fn acquire(root: &Path, key: Digest) -> io::Result<Self> {
        let path = root.join(key.to_hex());
        loop {
            let file = match open_key_dir(&path) {
                Err(e) if e.kind() == io::ErrorKind::NotFound => {
                    fs::create_dir_all(&path)?;
                    continue;
                }
                other => other?,
            };
            file.lock()?;
            if same_directory(&file, &path)? {
                return Ok(Self { path, _lease: file });
            }
        }
    }

    #[cfg(windows)]
    fn acquire(root: &Path, key: Digest) -> io::Result<Self> {
        fs::create_dir_all(root)?;
        let _root = crate::windows_fs::Directory::open(root)?;
        let path = root.join(key.to_hex());
        let lease = stripe(&path)?;
        lease.lock()?;
        match fs::create_dir(&path) {
            Err(e) if e.kind() != io::ErrorKind::AlreadyExists => return Err(e),
            _ => {}
        }
        let directory = Some(crate::windows_fs::Directory::open(&path)?);
        Ok(Self { path, directory, _lease: lease })
    }

    fn read(&self) -> io::Result<Vec<u8>> {
        #[cfg(unix)]
        let file = {
            let stat = statat(&self._lease, "evidence", AtFlags::SYMLINK_NOFOLLOW)?;
            if FileType::from_raw_mode(stat.st_mode) != FileType::RegularFile {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "expected regular evidence",
                ));
            }
            File::from(openat(
                &self._lease,
                "evidence",
                OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC,
                Mode::empty(),
            )?)
        };
        #[cfg(windows)]
        let file = {
            let path = self.path.join("evidence");
            if !fs::symlink_metadata(&path)?.is_file() {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "expected regular evidence",
                ));
            }
            crate::windows_fs::regular(&path)?
        };
        // Bound the file we actually opened, including growth during the read.
        let meta = file.metadata()?;
        if !meta.is_file() || meta.len() > native_proof::MAX_EVIDENCE_BYTES as u64 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "invalid witness cache entry",
            ));
        }
        let mut bytes = Vec::with_capacity(meta.len() as usize);
        file.take(native_proof::MAX_EVIDENCE_BYTES as u64 + 1)
            .read_to_end(&mut bytes)?;
        if bytes.len() > native_proof::MAX_EVIDENCE_BYTES {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "oversize witness cache entry",
            ));
        }
        Ok(bytes)
    }

    fn remove(&self, name: &str) -> io::Result<()> {
        #[cfg(unix)]
        {
            Ok(unlinkat(&self._lease, name, AtFlags::empty())?)
        }
        #[cfg(windows)]
        fs::remove_file(self.path.join(name))
    }

    fn publish(&self, bytes: &[u8]) -> io::Result<()> {
        // Only the holder can write here. A crashed publisher may have left staging.
        match self.remove(".staging") {
            Err(e) if e.kind() != io::ErrorKind::NotFound => return Err(e),
            _ => {}
        }
        #[cfg(unix)]
        let mut file = File::from(openat(
            &self._lease,
            ".staging",
            OFlags::WRONLY | OFlags::CREATE | OFlags::EXCL | OFlags::CLOEXEC | OFlags::NOFOLLOW,
            Mode::RUSR | Mode::WUSR,
        )?);
        #[cfg(windows)]
        let temp = self.path.join(".staging");
        #[cfg(windows)]
        let mut file = File::create_new(&temp)?;
        file.write_all(bytes)?;
        drop(file);
        #[cfg(unix)]
        {
            Ok(renameat(&self._lease, ".staging", &self._lease, "evidence")?)
        }
        #[cfg(windows)]
        fs::rename(temp, self.path.join("evidence"))
    }
}

impl Drop for Slot {
    fn drop(&mut self) {
        // Clean staging after failed publication. An empty key for an open goal
        // must not retain a directory forever. Waiting producers recheck its inode.
        let _ = self.remove(".staging");
        #[cfg(unix)]
        if matches!(
            statat(&self._lease, "evidence", AtFlags::SYMLINK_NOFOLLOW),
            Err(rustix::io::Errno::NOENT)
        ) && same_directory(&self._lease, &self.path).unwrap_or(false)
        {
            let _ = fs::remove_dir(&self.path);
        }
        #[cfg(windows)]
        if !self.path.join("evidence").exists() {
            drop(self.directory.take());
            let _ = fs::remove_dir(&self.path);
        }
    }
}

#[cfg(unix)]
fn same_directory(file: &File, path: &Path) -> io::Result<bool> {
    let current = match fs::symlink_metadata(path) {
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(false),
        other => other?,
    };
    if !current.is_dir() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "expected witness key directory",
        ));
    }
    let held = file.metadata()?;
    Ok((held.dev(), held.ino()) == (current.dev(), current.ino()))
}

pub(crate) fn attempt(
    directory: Option<&Path>,
    key: Digest,
    definitions: &ukehi::DefinitionBodies,
    g: &Generated,
    base: Digest,
    i: usize,
) -> (Outcome, WitnessUse) {
    let slot = directory.and_then(|dir| Slot::acquire(dir, key).ok());
    let mut used = WitnessUse {
        key,
        status: if directory.is_some() {
            CacheStatus::Unavailable
        } else {
            CacheStatus::Disabled
        },
        stored: false,
        searched: false,
        replays: 0,
        bytes_read: 0,
        bytes_written: 0,
    };
    if let Some(slot) = &slot {
        used.status = match slot.read() {
            Ok(bytes) => {
                used.bytes_read = bytes.len();
                used.replays += 1;
                let mut outcome = native_proof::replay_cached(definitions, g, base, i, &bytes);
                match &mut outcome {
                    Outcome::Accepted { cached, .. } => {
                        *cached = true;
                        used.status = CacheStatus::Hit;
                        return (outcome, used);
                    }
                    Outcome::Open {
                        reason: ukehi::OpenReason::Inconclusive,
                        ..
                    } => {
                        // Keep the candidate on an infrastructure failure. Fresh search
                        // may find a witness the checker can replay on this host.
                        CacheStatus::Unavailable
                    }
                    Outcome::Open { .. } => CacheStatus::Rejected,
                }
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => CacheStatus::Miss,
            Err(e) if e.kind() == io::ErrorKind::InvalidData => CacheStatus::Rejected,
            Err(_) => CacheStatus::Unavailable,
        };
        if used.status == CacheStatus::Rejected {
            let _ = slot.remove("evidence");
        }
    }
    used.searched = true;
    let result = native_proof::search(definitions, g, base, i, &mut used.replays);
    if let (Some(slot), Outcome::Accepted { evidence, .. }) = (slot, &result) {
        if slot.publish(evidence).is_ok() {
            used.stored = true;
            used.bytes_written = evidence.len();
        }
    }
    (result, used)
}

/// Trimming reads every entry of a store that can hold hundreds of thousands. Writes
/// within this interval may exceed the budget until the next pass.
const TRIM_INTERVAL: Duration = Duration::from_secs(3600);

/// Whether the last pass began at least an interval ago. If so, record that one begins now.
/// An unreadable or future time counts as due.
fn trim_due(root: &Path, now: SystemTime) -> bool {
    let marker = root.join(".trimmed");
    let last = fs::symlink_metadata(&marker).and_then(|m| m.modified());
    if last.is_ok_and(|t| now.duration_since(t).is_ok_and(|age| age < TRIM_INTERVAL)) {
        return false;
    }
    // Replace the marker instead of following a link to some other file.
    let _ = fs::remove_file(&marker);
    let _ = File::create_new(&marker);
    true
}

/// Oldest-published objects are reclaimed first. A busy key is skipped until a later pass.
/// If another process is trimming, there is nothing to wait for.
fn trim(root: &Path, budget: u64) {
    // Concurrent size scans could each evict more than necessary. This lease covers
    // only collectors. Reading, producing and publishing witnesses use per-key leases.
    #[cfg(unix)]
    let collector = File::open(root);
    #[cfg(windows)]
    let collector = crate::release::lock_file(&root.join(".collect.lock"));
    let Ok(collector) = collector else {
        return;
    };
    if collector.try_lock().is_err() {
        return;
    }
    let Ok(entries) = fs::read_dir(root) else {
        return;
    };
    let mut objects = Vec::new();
    let mut total = 0u64;
    for entry in entries.flatten() {
        let name = entry.file_name();
        let name = name.as_encoded_bytes();
        if name.len() != 64
            || !name.iter().all(u8::is_ascii_hexdigit)
            || !entry.file_type().is_ok_and(|ty| ty.is_dir())
        {
            continue;
        }
        let path = entry.path();
        #[cfg(windows)]
        if fs::symlink_metadata(&path).map_or(true, |m| {
            use std::os::windows::fs::MetadataExt;
            m.file_attributes() & 0x400 != 0
        }) { continue; }
        let Ok(meta) = fs::symlink_metadata(path.join("evidence")) else {
            // A producer could have exited between staging and publication. A
            // live producer holds this directory lease and keeps its staging.
            drop(try_lease(&path));
            continue;
        };
        if meta.is_file() {
            total = total.saturating_add(meta.len());
            objects.push((
                meta.modified().unwrap_or(SystemTime::UNIX_EPOCH),
                path,
                meta.len(),
            ));
        }
    }
    if total <= budget {
        return;
    }
    objects.sort_unstable();
    for (_, path, size) in objects {
        if total <= budget {
            break;
        }
        let Some(slot) = try_lease(&path) else {
            continue;
        };
        if slot.remove("evidence").is_ok() {
            total = total.saturating_sub(size);
        }
    }
}

#[cfg(unix)]
fn try_lease(path: &Path) -> Option<Slot> {
    let file = open_key_dir(path).ok()?;
    file.try_lock().ok()?;
    same_directory(&file, path).ok()?.then(|| Slot {
        path: path.to_owned(),
        _lease: file,
    })
}

// LockFileEx operates on files. Stable stripes let an idle key directory be
// collected while a producer waits without allowing two locks for the same key.
#[cfg(windows)]
fn stripe(path: &Path) -> io::Result<File> {
    let prefix = path.file_name().and_then(|n| n.to_str()).and_then(|n| n.get(..2))
        .filter(|p| p.bytes().all(|b| b.is_ascii_hexdigit()))
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidInput, "invalid witness key"))?;
    crate::release::lock_file(&path.with_file_name(format!(".slot-{prefix}.lock")))
}

#[cfg(windows)]
fn try_lease(path: &Path) -> Option<Slot> {
    let lease = stripe(path).ok()?;
    lease.try_lock().ok()?;
    let directory = Some(crate::windows_fs::Directory::open(path).ok()?);
    Some(Slot { path: path.to_owned(), directory, _lease: lease })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn concurrent_producers_publish_once_and_active_leases_survive_trim() {
        use std::sync::atomic::{AtomicUsize, Ordering};
        let temp = crate::native::WorkDir::create(&std::env::temp_dir()).unwrap();
        let root = temp.path();
        let key = Digest([5; 32]);
        let producers = AtomicUsize::new(0);
        std::thread::scope(|scope| {
            for _ in 0..8 {
                scope.spawn(|| {
                    let slot = Slot::acquire(root, key).unwrap();
                    match slot.read() {
                        Ok(bytes) => assert_eq!(bytes, b"candidate"),
                        Err(e) if e.kind() == io::ErrorKind::NotFound => {
                            producers.fetch_add(1, Ordering::Relaxed);
                            slot.publish(b"candidate").unwrap();
                        }
                        Err(e) => panic!("{e}"),
                    }
                });
            }
        });
        assert_eq!(producers.load(Ordering::Relaxed), 1);
        let held = Slot::acquire(root, key).unwrap();
        let other = Slot::acquire(root, Digest([6; 32])).unwrap();
        other.publish(b"other").unwrap();
        let other_path = other.path.clone();
        drop(other);
        // A process that another test spawns at this moment inherits the lease's
        // descriptor until it executes. Trimming skips a busy key until a later pass.
        let reclaimed = |path: &Path| {
            (0..500).any(|_| {
                trim(root, 0);
                !path.exists() || {
                    std::thread::sleep(std::time::Duration::from_millis(10));
                    false
                }
            })
        };
        assert!(reclaimed(&other_path));
        assert_eq!(held.read().unwrap(), b"candidate");
        drop(held);
        assert!(reclaimed(&root.join(key.to_hex())));
    }

    #[test]
    fn a_pass_neither_repeats_soon_nor_waits_for_another() {
        let temp = crate::native::WorkDir::create(&std::env::temp_dir()).unwrap();
        let root = temp.path();
        let start = SystemTime::now();
        assert!(trim_due(root, start));
        assert!(!trim_due(root, start + TRIM_INTERVAL / 2));
        assert!(trim_due(root, start + TRIM_INTERVAL * 2));
        // A clock that was set back does not switch trimming off.
        assert!(trim_due(root, start - TRIM_INTERVAL));
        #[cfg(unix)]
        {
            let slot = Slot::acquire(root, Digest([7; 32])).unwrap();
            slot.publish(b"kept").unwrap();
            let evidence = slot.path.join("evidence");
            drop(slot);
            let busy = File::open(root).unwrap();
            busy.lock().unwrap();
            trim(root, 0);
            assert!(evidence.exists());
        }
    }

    #[test]
    fn rejects_oversize_and_linked_objects_before_replay() {
        let temp = crate::native::WorkDir::create(&std::env::temp_dir()).unwrap();
        let slot = Slot::acquire(temp.path(), Digest([3; 32])).unwrap();
        let evidence = slot.path.join("evidence");
        let oversized = File::create_new(&evidence).unwrap();
        oversized
            .set_len(native_proof::MAX_EVIDENCE_BYTES as u64 + 1)
            .unwrap();
        assert_eq!(slot.read().unwrap_err().kind(), io::ErrorKind::InvalidData);
        fs::remove_file(&evidence).unwrap();
        #[cfg(unix)]
        {
            std::os::unix::fs::symlink("elsewhere", &evidence).unwrap();
            assert_eq!(slot.read().unwrap_err().kind(), io::ErrorKind::InvalidData);
        }
    }

    #[cfg(unix)]
    #[test]
    fn witness_io_stays_with_the_leased_directory() {
        use std::os::unix::fs::PermissionsExt;

        let temp = crate::native::WorkDir::create(&std::env::temp_dir()).unwrap();
        let slot = Slot::acquire(temp.path(), Digest([9; 32])).unwrap();
        slot.publish(b"first").unwrap();
        let held = temp.path().join("held");
        let replacement = slot.path.clone();
        fs::rename(&replacement, &held).unwrap();
        fs::create_dir(&replacement).unwrap();
        fs::write(replacement.join("evidence"), b"other").unwrap();
        fs::write(replacement.join(".staging"), b"pending").unwrap();

        assert_eq!(slot.read().unwrap(), b"first");
        slot.publish(b"second").unwrap();
        let evidence = held.join("evidence");
        assert_eq!(fs::read(&evidence).unwrap(), b"second");
        assert_eq!(
            fs::metadata(&evidence).unwrap().permissions().mode() & 0o077,
            0
        );
        slot.remove("evidence").unwrap();
        assert!(!evidence.exists());
        drop(slot);
        assert_eq!(fs::read(replacement.join("evidence")).unwrap(), b"other");
        assert_eq!(fs::read(replacement.join(".staging")).unwrap(), b"pending");
    }
}
