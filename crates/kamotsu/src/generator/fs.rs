//! Trusted host-side I/O. Guest paths never reach this module. Resolve declared
//! components relative to directory descriptors, without following symlinks.
use rustix::fs::{
    linkat, mkdirat, open, openat, renameat, statat, unlinkat, AtFlags, FileType, Mode, OFlags,
};
use std::collections::BTreeMap;
use std::fs::File;
use std::io::{self, Read, Write};
use std::os::unix::fs::PermissionsExt;
use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};

pub(super) type Directory = File;

pub(super) fn lock(directory: &Directory, write: bool) -> io::Result<()> {
    if write { directory.lock() } else { directory.lock_shared() }
}

const DIR: OFlags = OFlags::RDONLY
    .union(OFlags::DIRECTORY)
    .union(OFlags::CLOEXEC)
    .union(OFlags::NOFOLLOW);

pub(super) fn directory(root: &Path) -> io::Result<File> {
    Ok(File::from(open(root, DIR, Mode::empty())?))
}

fn regular(dir: &File, name: &str) -> io::Result<File> {
    let stat = statat(dir, name, AtFlags::SYMLINK_NOFOLLOW)?;
    if FileType::from_raw_mode(stat.st_mode) != FileType::RegularFile {
        return Err(io::Error::other("expected a regular file"));
    }
    let fd = openat(
        dir,
        name,
        OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC,
        Mode::empty(),
    )?;
    let file = File::from(fd);
    if !file.metadata()?.is_file() {
        return Err(io::Error::other("expected a regular file"));
    }
    Ok(file)
}

fn contents(file: File) -> io::Result<Vec<u8>> {
    let mut bytes = Vec::new();
    file.take(super::INPUT_LIMIT as u64 + 1)
        .read_to_end(&mut bytes)?;
    if bytes.len() > super::INPUT_LIMIT {
        return Err(io::Error::other("generator file exceeds 32 MiB"));
    }
    Ok(bytes)
}

pub(super) fn read_at(root: &File, path: &str) -> io::Result<Vec<u8>> {
    let mut dir = root.try_clone()?;
    let mut parts = path.split('/').peekable();
    while let Some(part) = parts.next() {
        if part.is_empty() || part == "." || part == ".." {
            return Err(io::Error::other("expected a relative generator path"));
        }
        if parts.peek().is_none() {
            return contents(regular(&dir, part)?);
        }
        dir = File::from(openat(&dir, part, DIR, Mode::empty())?);
    }
    Err(io::Error::other("empty generator path"))
}

struct Stage<'a> {
    parent: &'a File,
    name: String,
    dir: File,
    files: Vec<String>,
    keep: bool,
}

impl<'a> Stage<'a> {
    fn create(parent: &'a File) -> io::Result<Self> {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        loop {
            let name = format!(
                ".kamotsu-generate-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            );
            match mkdirat(parent, name.as_str(), Mode::RWXU) {
                Ok(()) => {
                    let dir = File::from(openat(parent, name.as_str(), DIR, Mode::empty())?);
                    return Ok(Self {
                        parent,
                        name,
                        dir,
                        files: Vec::new(),
                        keep: false,
                    });
                }
                Err(rustix::io::Errno::EXIST) => continue,
                Err(e) => return Err(e.into()),
            }
        }
    }
}

impl Drop for Stage<'_> {
    fn drop(&mut self) {
        if !self.keep {
            for name in &self.files {
                let _ = unlinkat(&self.dir, name.as_str(), AtFlags::empty());
            }
            let _ = unlinkat(self.parent, self.name.as_str(), AtFlags::REMOVEDIR);
        }
    }
}

/// Validate all destinations, stage complete files and reserve rollback links
/// before changing any output. Publication replaces directory entries (including
/// multiply-linked files), never truncating another file that shares an inode.
pub(super) fn publish(root: &File, outputs: &BTreeMap<String, Vec<u8>>) -> io::Result<usize> {
    let src = match openat(root, "src", DIR, Mode::empty()) {
        Err(rustix::io::Errno::NOENT) => {
            mkdirat(root, "src", Mode::from_bits_truncate(0o755))?;
            openat(root, "src", DIR, Mode::empty())?
        }
        other => other?,
    };
    let src = File::from(src);
    let mut changes = Vec::new();
    for (path, bytes) in outputs {
        let name = path
            .strip_prefix("src/")
            .filter(|s| !s.is_empty() && !s.contains('/') && *s != "." && *s != "..")
            .ok_or_else(|| io::Error::other(format!("invalid generated source path {path}")))?;
        let old_mode = match regular(&src, name) {
            Ok(file) => {
                let meta = file.metadata()?;
                if meta.len() == bytes.len() as u64 && contents(file)? == *bytes {
                    continue;
                }
                Some(Mode::from_bits_truncate(
                    (meta.permissions().mode() & 0o777) as _,
                ))
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => None,
            Err(e) => return Err(io::Error::other(format!("{path}: {e}"))),
        };
        changes.push((name, bytes, old_mode));
    }
    if changes.is_empty() {
        return Ok(0);
    }
    let mut stage = Stage::create(&src)?;
    for (i, &(name, bytes, mode)) in changes.iter().enumerate() {
        let temp = format!("new-{i}");
        let mut file = File::from(openat(
            &stage.dir,
            temp.as_str(),
            OFlags::CREATE | OFlags::EXCL | OFlags::WRONLY | OFlags::CLOEXEC,
            mode.unwrap_or(Mode::from_bits_truncate(0o644)),
        )?);
        stage.files.push(temp);
        if let Some(mode) = mode {
            rustix::fs::fchmod(&file, mode)?;
        }
        file.write_all(bytes)?;
        file.sync_all()?;
        if mode.is_some() {
            let backup = format!("old-{i}");
            linkat(&src, name, &stage.dir, backup.as_str(), AtFlags::empty())?;
            stage.files.push(backup);
        }
    }
    for (i, &(name, _, _)) in changes.iter().enumerate() {
        if let Err(e) = renameat(&stage.dir, format!("new-{i}").as_str(), &src, name) {
            for (j, &(old_name, _, old_mode)) in changes[..i].iter().enumerate().rev() {
                let restore = if old_mode.is_some() {
                    renameat(&stage.dir, format!("old-{j}").as_str(), &src, old_name)
                } else {
                    unlinkat(&src, old_name, AtFlags::empty())
                };
                if let Err(restore) = restore {
                    stage.keep = true;
                    return Err(io::Error::other(format!("cannot publish src/{name}: {e}; rollback of src/{old_name} failed: {restore}; retained src/{}", stage.name)));
                }
            }
            return Err(e.into());
        }
    }
    Ok(changes.len())
}
