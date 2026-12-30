//! Keep the lock, previous history and new record in one opened directory.
use super::{History, FILE};
use std::fs::File;
use std::io;
use std::path::Path;

#[cfg(unix)]
use rustix::fs::{mkdirat, open, openat, Mode, OFlags};

const LOCK: &str = "build-history.lock";

pub(super) struct Store {
    #[cfg(unix)]
    dir: File,
    #[cfg(windows)]
    dir: crate::windows_fs::Directory,
}

impl Store {
    /// Honor the package root chosen by the caller. Both descendants belong
    /// to this package. A read-only query must never create either of them.
    pub(super) fn open(root: &Path, create: bool) -> io::Result<Self> {
        #[cfg(unix)]
        let mut dir = {
            let flags = OFlags::RDONLY | OFlags::DIRECTORY | OFlags::CLOEXEC;
            File::from(open(root, flags, Mode::empty())?)
        };
        #[cfg(windows)]
        let mut dir = crate::windows_fs::Directory::open(root)?;

        for name in ["target", "kamotsu"] {
            #[cfg(unix)]
            {
                let flags = OFlags::RDONLY | OFlags::DIRECTORY | OFlags::CLOEXEC | OFlags::NOFOLLOW;
                dir = File::from(match openat(&dir, name, flags, Mode::empty()) {
                    Err(rustix::io::Errno::NOENT) if create => {
                        match mkdirat(&dir, name, Mode::from_raw_mode(0o777)) {
                            Ok(()) | Err(rustix::io::Errno::EXIST) => {}
                            Err(e) => return Err(e.into()),
                        }
                        openat(&dir, name, flags, Mode::empty())?
                    }
                    result => result?,
                });
            }
            #[cfg(windows)]
            {
                if create {
                    match std::fs::create_dir(dir.path().join(name)) {
                        Err(e) if e.kind() != io::ErrorKind::AlreadyExists => return Err(e),
                        _ => {}
                    }
                }
                dir = dir.child(name)?;
            }
        }
        Ok(Self { dir })
    }

    pub(super) fn lock(&self) -> io::Result<File> {
        #[cfg(unix)]
        let lock = {
            use std::os::unix::fs::MetadataExt;
            let flags = OFlags::WRONLY
                | OFlags::NOFOLLOW
                | OFlags::NONBLOCK
                | OFlags::CLOEXEC
                | OFlags::NOCTTY;
            // On macOS a simultaneous first creation with O_NOFOLLOW can
            // return ENOENT to a losing writer. Reopen the winner's file
            // once, relative to the same directory and without creating it.
            let opened = openat(
                &self.dir,
                LOCK,
                flags | OFlags::CREATE,
                Mode::from_raw_mode(0o666),
            );
            let file = File::from(match opened {
                Err(rustix::io::Errno::NOENT) => openat(&self.dir, LOCK, flags, Mode::empty())?,
                result => result?,
            });
            let meta = file.metadata()?;
            if !meta.is_file() || meta.nlink() != 1 {
                return Err(io::Error::other(
                    "expected a regular build history lock with one link",
                ));
            }
            file
        };
        #[cfg(windows)]
        let lock = crate::release::lock_file(&self.dir.path().join(LOCK))?;
        lock.lock()?;
        Ok(lock)
    }

    pub(super) fn read(&self) -> io::Result<History> {
        #[cfg(unix)]
        let file = {
            let flags = OFlags::RDONLY
                | OFlags::NOFOLLOW
                | OFlags::NONBLOCK
                | OFlags::CLOEXEC
                | OFlags::NOCTTY;
            File::from(openat(&self.dir, FILE, flags, Mode::empty())?)
        };
        #[cfg(windows)]
        let file = crate::windows_fs::regular(&self.dir.path().join(FILE))?;
        // Only malformed JSON should trigger history recovery. An I/O error,
        // including a length change, must leave the existing record alone.
        let bytes = ofuda::inventory::read_regular(&file).map_err(io::Error::other)?;
        serde_json::from_slice(&bytes).map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))
    }

    pub(super) fn write(&self, history: &History) -> io::Result<()> {
        let bytes = serde_json::to_vec(history).map_err(io::Error::other)?;
        crate::commands::publish_in_directory(&self.dir, FILE.as_ref(), &[&bytes])
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::native::WorkDir;
    use std::fs;

    #[test]
    fn queries_do_not_create_history_and_locks_are_single_link_files() {
        let work = WorkDir::create(&std::env::temp_dir()).unwrap();
        let root = work.path();
        assert!(Store::open(root, false).is_err());
        assert!(!root.join("target").exists());
        let store = Store::open(root, true).unwrap();
        let dir = root.join("target/kamotsu");
        fs::create_dir(dir.join(FILE)).unwrap();
        assert!(store.read().is_err());
        fs::write(root.join("other"), b"original").unwrap();
        fs::hard_link(root.join("other"), dir.join(LOCK)).unwrap();
        assert!(store.lock().is_err());
        assert_eq!(fs::read(root.join("other")).unwrap(), b"original");
    }

    #[cfg(unix)]
    #[test]
    fn linked_target_is_refused_for_queries_and_writes() {
        use std::os::unix::fs::symlink;
        let work = WorkDir::create(&std::env::temp_dir()).unwrap();
        let root = work.path();
        let other = root.join("other");
        fs::create_dir(&other).unwrap();
        symlink(&other, root.join("target")).unwrap();
        assert!(Store::open(root, false).is_err());
        assert!(Store::open(root, true).is_err());
        assert!(!other.join("kamotsu").exists());
    }

    #[cfg(unix)]
    #[test]
    fn renamed_directory_keeps_the_lock_read_and_publication_together() {
        use std::os::unix::fs::symlink;
        let work = WorkDir::create(&std::env::temp_dir()).unwrap();
        let root = work.path();
        let store = Store::open(root, true).unwrap();
        let dir = root.join("target/kamotsu");
        let moved = root.join("original");
        fs::rename(&dir, &moved).unwrap();
        symlink(root, &dir).unwrap();
        assert!(Store::open(root, true).is_err());
        let _lock = store.lock().unwrap();
        store.write(&History::default()).unwrap();
        store.read().unwrap();
        assert!(moved.join(LOCK).is_file() && moved.join(FILE).is_file());
        assert!(!root.join(LOCK).exists() && !root.join(FILE).exists());
    }

    #[cfg(unix)]
    #[test]
    fn history_never_follows_linked_entries_or_reads_a_pipe() {
        use std::os::unix::fs::symlink;
        let work = WorkDir::create(&std::env::temp_dir()).unwrap();
        let root = work.path();
        let store = Store::open(root, true).unwrap();
        let dir = root.join("target/kamotsu");
        let bytes = serde_json::to_vec(&History::default()).unwrap();
        let other = root.join("other");
        fs::write(&other, &bytes).unwrap();
        symlink(&other, dir.join(FILE)).unwrap();
        symlink(&other, dir.join(LOCK)).unwrap();
        assert!(store.lock().is_err());
        assert!(store.read().is_err());
        assert!(store.write(&History::default()).is_err());
        assert_eq!(fs::read(&other).unwrap(), bytes);
        fs::remove_file(dir.join(FILE)).unwrap();
        assert!(std::process::Command::new("mkfifo")
            .arg(dir.join(FILE))
            .status()
            .unwrap()
            .success());
        assert!(store.read().is_err());
    }
}
