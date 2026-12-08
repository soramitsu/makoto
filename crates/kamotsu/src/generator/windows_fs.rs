//! Windows generator paths are resolved under open, non-reparse directories.
use crate::native::WorkDir;
use crate::windows_fs::{check_component, regular};
use crate::windows_host::ensure_child;
pub(super) use crate::windows_host::package_lock as lock;
use std::collections::BTreeMap;
use std::fs::{self, File};
use std::io::{self, Read, Write};
use std::path::Path;

pub(super) use crate::windows_fs::Directory;

pub(super) fn directory(root: &Path) -> io::Result<Directory> {
    Directory::open(root)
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

pub(super) fn read_at(root: &Directory, path: &str) -> io::Result<Vec<u8>> {
    let mut parent = root.path().to_owned();
    let mut parts = path.split('/').peekable();
    while let Some(part) = parts.next() {
        check_component(part)?;
        if parts.peek().is_none() {
            let directory = Directory::open(&parent)?;
            return contents(regular(&directory.path().join(part))?);
        }
        parent.push(part);
    }
    Err(io::Error::other("empty generator path"))
}

pub(super) fn publish(root: &Directory, outputs: &BTreeMap<String, Vec<u8>>) -> io::Result<usize> {
    let src = ensure_child(root, "src")?;
    let mut changes = Vec::new();
    for (path, bytes) in outputs {
        let name = path
            .strip_prefix("src/")
            .ok_or_else(|| io::Error::other("invalid output directory"))?;
        check_component(name)?;
        let dest = src.path().join(name);
        let exists = match regular(&dest) {
            Ok(file) => {
                if file.metadata()?.len() == bytes.len() as u64 && contents(file)? == *bytes {
                    continue;
                }
                true
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => false,
            Err(e) => return Err(e),
        };
        changes.push((dest, bytes, exists));
    }
    if changes.is_empty() {
        return Ok(0);
    }
    let stage = WorkDir::create(src.path())?;
    let staged_dir = Directory::open(stage.path())?;
    for (i, (dest, bytes, exists)) in changes.iter().enumerate() {
        let mut file = File::create_new(staged_dir.path().join(format!("new-{i}")))?;
        file.write_all(bytes)?;
        file.sync_all()?;
        if *exists {
            fs::hard_link(dest, staged_dir.path().join(format!("old-{i}")))?;
        }
    }
    for (i, (dest, _, _)) in changes.iter().enumerate() {
        if let Err(err) = fs::rename(staged_dir.path().join(format!("new-{i}")), dest) {
            for (j, (old, _, existed)) in changes[..i].iter().enumerate().rev() {
                let restored = if *existed {
                    fs::rename(staged_dir.path().join(format!("old-{j}")), old)
                } else {
                    fs::remove_file(old)
                };
                if let Err(rollback) = restored {
                    let message = format!(
                        "publish failed: {err}; rollback failed: {rollback}; retained {}",
                        stage.path().display()
                    );
                    std::mem::forget(stage);
                    return Err(io::Error::other(message));
                }
            }
            return Err(err);
        }
    }
    Ok(changes.len())
}
