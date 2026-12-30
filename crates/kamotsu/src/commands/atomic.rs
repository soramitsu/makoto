//! Publish a complete file with one rename in the directory used for staging.
use std::ffi::OsStr;
use std::fs::File;
use std::io::{self, Write};
use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};

#[cfg(unix)]
use rustix::fs::{open, openat, renameat, statat, unlinkat, AtFlags, FileType, Mode, OFlags};
#[cfg(unix)]
type Directory = File;
#[cfg(windows)]
use crate::windows_fs::Directory;

fn directory(path: &Path) -> io::Result<Directory> {
    #[cfg(unix)]
    {
        #[cfg(any(target_os = "linux", target_os = "android", target_os = "freebsd"))]
        let access = OFlags::PATH;
        #[cfg(not(any(target_os = "linux", target_os = "android", target_os = "freebsd")))]
        let access = OFlags::RDONLY;
        let flags = access | OFlags::DIRECTORY | OFlags::CLOEXEC;
        Ok(open(path, flags, Mode::empty())?.into())
    }
    #[cfg(windows)]
    Directory::open(path)
}

/// Write `bytes` to a new sibling, then atomically replace the destination.
pub fn write_atomic(path: &Path, bytes: &[u8]) -> io::Result<()> {
    write_parts(path, &[bytes])
}

pub(super) fn write_parts(path: &Path, parts: &[&[u8]]) -> io::Result<()> {
    let name = path
        .file_name()
        // Path components discard trailing separators and '/.'. Preserve
        // the requirement that the caller named a file, not a directory.
        .filter(|name| {
            path.as_os_str()
                .as_encoded_bytes()
                .ends_with(name.as_encoded_bytes())
        })
        .ok_or_else(|| io::Error::other("expected a file name"))?;
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    publish(&directory(parent)?, name, parts)
}

/// Sources and scripts are package-relative. Keep the caller's choice of
/// root, and open each directory below that root without following links.
pub(super) fn write_source(root: &Path, path: &str, bytes: &[u8]) -> io::Result<()> {
    let mut dir = directory(root)?;
    let mut parts = path.split('/').peekable();
    while let Some(name) = parts.next() {
        if matches!(name, "" | "." | "..") || name.contains('\\') {
            return Err(io::Error::other("invalid package path"));
        }
        if parts.peek().is_none() {
            return publish(&dir, name.as_ref(), &[bytes]);
        }
        #[cfg(unix)]
        {
            let flags = OFlags::RDONLY | OFlags::DIRECTORY | OFlags::CLOEXEC | OFlags::NOFOLLOW;
            dir = openat(&dir, name, flags, Mode::empty())?.into();
        }
        #[cfg(windows)]
        {
            dir = dir.child(name)?;
        }
    }
    Err(io::Error::other("empty package path"))
}

pub(crate) fn publish(dir: &Directory, name: &OsStr, parts: &[&[u8]]) -> io::Result<()> {
    static NEXT: AtomicU64 = AtomicU64::new(0);
    let names = (0..64).map(|_| {
        let n = NEXT.fetch_add(1, Ordering::Relaxed);
        format!(".kamotsu-write-{}-{n}", std::process::id())
    });
    stage(dir, name, parts, names)
}

fn stage(
    dir: &Directory,
    name: &OsStr,
    parts: &[&[u8]],
    names: impl Iterator<Item = String>,
) -> io::Result<()> {
    #[cfg(unix)]
    let mode = match statat(dir, name, AtFlags::SYMLINK_NOFOLLOW) {
        // Do not widen private files. New files still respect the process umask.
        Ok(s) if FileType::from_raw_mode(s.st_mode) == FileType::RegularFile => {
            Mode::from_raw_mode(s.st_mode & 0o666)
        }
        Ok(_) => return Err(io::Error::other("expected a regular output file")),
        Err(rustix::io::Errno::NOENT) => Mode::from_raw_mode(0o666),
        Err(e) => return Err(e.into()),
    };
    #[cfg(windows)]
    let target = {
        use std::os::windows::fs::MetadataExt;
        crate::windows_fs::check_component(
            name.to_str()
                .ok_or_else(|| io::Error::other("invalid output name"))?,
        )?;
        let target = dir.path().join(name);
        match std::fs::symlink_metadata(&target) {
            Ok(m) if m.is_file() && m.file_attributes() & 0x400 == 0 => (),
            Ok(_) => return Err(io::Error::other("expected a regular output file")),
            Err(e) if e.kind() == io::ErrorKind::NotFound => (),
            Err(e) => return Err(e),
        }
        target
    };

    for tmp in names {
        if name.as_encoded_bytes().eq_ignore_ascii_case(tmp.as_bytes()) {
            continue;
        }
        // A collision belongs to another writer. Never truncate or remove it.
        #[cfg(unix)]
        let created = {
            let flags =
                OFlags::WRONLY | OFlags::CREATE | OFlags::EXCL | OFlags::CLOEXEC | OFlags::NOFOLLOW;
            openat(dir, tmp.as_str(), flags, mode)
                .map(File::from)
                .map_err(io::Error::from)
        };
        #[cfg(windows)]
        let created = File::create_new(dir.path().join(&tmp));
        let mut file = match created {
            Ok(f) => f,
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(e),
        };
        let result = parts.iter().try_for_each(|part| file.write_all(part));
        drop(file);
        let result = result.and_then(|()| {
            #[cfg(unix)]
            {
                Ok(renameat(dir, tmp.as_str(), dir, name)?)
            }
            #[cfg(windows)]
            std::fs::rename(dir.path().join(&tmp), &target)
        });
        if result.is_err() {
            #[cfg(unix)]
            let _ = unlinkat(dir, tmp.as_str(), AtFlags::empty());
            #[cfg(windows)]
            let _ = std::fs::remove_file(dir.path().join(&tmp));
        }
        return result;
    }
    Err(io::Error::new(
        io::ErrorKind::AlreadyExists,
        "cannot reserve a temporary output file",
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::native::WorkDir;
    use std::fs;

    #[test]
    fn directory_spellings_do_not_replace_files() {
        let work = WorkDir::create(&std::env::temp_dir()).unwrap();
        let output = work.path().join("record");
        fs::write(&output, b"original").unwrap();
        for spelling in ["record/", "record/.", "missing/"] {
            assert!(write_atomic(&work.path().join(spelling), b"new").is_err());
        }
        assert_eq!(fs::read(&output).unwrap(), b"original");
        assert!(!work.path().join("missing").exists());
    }

    #[test]
    fn collisions_never_modify_an_existing_file_or_the_destination() {
        let work = WorkDir::create(&std::env::temp_dir()).unwrap();
        let dir = directory(work.path()).unwrap();
        let output = work.path().join("record");
        let occupied = work.path().join("taken");
        fs::write(&output, b"old").unwrap();
        fs::write(&occupied, b"other").unwrap();
        let name = output.file_name().unwrap();
        let parts: &[&[u8]] = &[b"head", b"rows", b"tail"];
        let names = ["record", "taken"].into_iter().map(String::from);
        let err = stage(&dir, name, parts, names.clone()).unwrap_err();
        assert_eq!(err.kind(), io::ErrorKind::AlreadyExists);
        assert_eq!(fs::read(&output).unwrap(), b"old");
        stage(&dir, name, parts, names.chain(["free".into()])).unwrap();
        assert_eq!(fs::read(&output).unwrap(), b"headrowstail");
        assert_eq!(fs::read(&occupied).unwrap(), b"other");
        assert!(!work.path().join("free").exists());
    }

    #[test]
    fn parallel_writers_publish_one_complete_record() {
        let work = WorkDir::create(&std::env::temp_dir()).unwrap();
        let output = work.path().join("Kamotsu.lock");
        std::thread::scope(|scope| {
            for byte in 0..8 {
                let path = &output;
                scope.spawn(move || write_atomic(path, &[byte; 8192]).unwrap());
            }
        });
        let bytes = fs::read(&output).unwrap();
        assert_eq!(bytes.len(), 8192);
        assert!(bytes.iter().all(|&b| b == bytes[0]));
        assert_eq!(fs::read_dir(work.path()).unwrap().count(), 1);
    }

    #[cfg(unix)]
    #[test]
    fn source_writes_reject_links_and_preserve_restricted_access() {
        use std::os::unix::fs::{symlink, PermissionsExt};
        let work = WorkDir::create(&std::env::temp_dir()).unwrap();
        let root = work.path();
        fs::create_dir(root.join("src")).unwrap();
        let path = root.join("src/file.mkt");
        fs::write(&path, b"private").unwrap();
        fs::set_permissions(&path, fs::Permissions::from_mode(0o600)).unwrap();
        symlink("src", root.join("alias")).unwrap();
        symlink("file.mkt", root.join("src/link.mkt")).unwrap();
        for rel in [
            "alias/file.mkt",
            "src/link.mkt",
            "src/../src/file.mkt",
            "/file.mkt",
            "src",
        ] {
            assert!(write_source(root, rel, b"wrong").is_err());
        }
        assert_eq!(fs::read(&path).unwrap(), b"private");
        write_source(root, "src/file.mkt", b"new").unwrap();
        assert_eq!(fs::read(&path).unwrap(), b"new");
        assert_eq!(fs::metadata(&path).unwrap().permissions().mode() & 0o077, 0);
    }
}
