//! Windows publishes a generation by replacing a regular file containing its digest.
//! The executable, receipt and evidence are all accessed through the immutable path.

use super::{Difference, PublishError};
use crate::windows_fs::{regular, Directory};
use makoto_base::Digest;
use sha2::{Digest as _, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File, OpenOptions};
use std::io::{self, Read, Write};
use std::os::windows::fs::{MetadataExt, OpenOptionsExt};
use std::path::{Path, PathBuf};
use winapi_util::file::information;

const OPEN_REPARSE_POINT: u32 = 0x0020_0000;
const BACKUP_SEMANTICS: u32 = 0x0200_0000;
const REPARSE_POINT: u32 = 0x400;

// This handle can survive the rename into the generation store, allowing the
// installed directory's identity to be checked *after* it acquires its final name.
pub(super) fn open_stage(path: &Path) -> io::Result<File> {
    let file = OpenOptions::new()
        .read(true)
        .custom_flags(OPEN_REPARSE_POINT | BACKUP_SEMANTICS)
        .open(path)?;
    let meta = file.metadata()?;
    if !meta.is_dir() || meta.file_attributes() & REPARSE_POINT != 0 {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "expected an ordinary staging directory",
        ));
    }
    Ok(file)
}

pub(crate) fn lock_file(path: &Path) -> io::Result<File> {
    let file = OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .share_mode(3)
        .custom_flags(OPEN_REPARSE_POINT)
        .open(path)?;
    let meta = file.metadata()?;
    if !meta.is_file()
        || meta.file_attributes() & REPARSE_POINT != 0
        || information(&file)?.number_of_links() != 1
    {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "invalid lock file",
        ));
    }
    Ok(file)
}

type Inventory = BTreeMap<PathBuf, Option<[u8; 32]>>;

fn inventory(path: &Path) -> io::Result<Inventory> {
    fn walk(path: &Path, relative: &Path, entries: &mut Inventory) -> io::Result<()> {
        // Keep each ancestor pinned until its descendants have been inspected.
        let _dir = Directory::open(path)?;
        entries.insert(relative.to_owned(), None);
        for child in fs::read_dir(path)? {
            let child = child?;
            let name = child.file_name();
            let path = child.path();
            let relative = relative.join(name);
            let metadata = fs::symlink_metadata(&path)?;
            if metadata.file_attributes() & REPARSE_POINT != 0 {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("reparse point in release at {}", path.display()),
                ));
            }
            if metadata.is_dir() {
                walk(&path, &relative, entries)?;
            } else {
                let mut file = regular(&path)?;
                if information(&file)?.number_of_links() != 1 {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!("{} has another hard link", path.display()),
                    ));
                }
                let mut hash = Sha256::new();
                io::copy(&mut file, &mut hash)?;
                entries.insert(relative, Some(hash.finalize().into()));
            }
        }
        Ok(())
    }
    let mut entries = Inventory::new();
    walk(path, Path::new(""), &mut entries)?;
    Ok(entries)
}

fn current(pointer: &Path, releases: &Path) -> io::Result<Option<PathBuf>> {
    let file = match regular(pointer) {
        Ok(file) => file,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(e),
    };
    let mut bytes = Vec::new();
    file.take(66).read_to_end(&mut bytes)?;
    if bytes.len() != 65
        || bytes[64] != b'\n'
        || !bytes[..64]
            .iter()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(b))
    {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "invalid target/release generation digest",
        ));
    }
    Ok(Some(releases.join(
        std::str::from_utf8(&bytes[..64]).expect("ASCII digest"),
    )))
}

fn switch(pointer: &Path, id: &Digest) -> io::Result<()> {
    let tmp = pointer.with_file_name(format!(".release.{}", std::process::id()));
    // A previous process with this PID may have crashed. remove_file unlinks the
    // name itself. create_new rejects anything installed there in the meantime.
    match fs::remove_file(&tmp) {
        Err(e) if e.kind() != io::ErrorKind::NotFound => return Err(e),
        _ => {}
    }
    let mut file = File::create_new(&tmp)?;
    let result = writeln!(file, "{}", id.to_hex()).and_then(|_| file.sync_all());
    drop(file);
    result
        .and_then(|_| fs::rename(&tmp, pointer))
        .inspect_err(|_| {
            let _ = fs::remove_file(tmp);
        })
}

pub(super) fn publish_release(
    target: &Path,
    staged: &Path,
    ofuda: &Digest,
    sources: Option<(&str, Digest)>,
    anchor: Option<&File>,
) -> Result<PathBuf, PublishError> {
    let releases = target.join("releases");
    let io_error = |e: io::Error| {
        PublishError::Other(format!(
            "cannot publish release at {}: {e}",
            target.display()
        ))
    };
    fs::create_dir_all(&releases).map_err(io_error)?;
    let _store = Directory::open(&releases).map_err(io_error)?;
    let guard = lock_file(&releases.join(".publish.lock")).map_err(io_error)?;
    guard.lock().map_err(io_error)?;
    let store_path = releases.canonicalize().map_err(io_error)?;
    let stage_path = staged.canonicalize().map_err(io_error)?;
    if stage_path.starts_with(&store_path) || store_path.starts_with(&stage_path) {
        return Err(format!(
            "staging directory {} overlaps release store {}",
            staged.display(),
            releases.display()
        )
        .into());
    }
    let opened = open_stage(staged).map_err(io_error)?;
    let id = |f: &File| information(f).map(|i| (i.volume_serial_number(), i.file_index()));
    let stage_id = id(&opened).map_err(io_error)?;
    if let Some(first) = anchor {
        if id(first).map_err(io_error)? != stage_id {
            return Err("staging directory was replaced".to_owned().into());
        }
    }
    let expected = inventory(staged).map_err(io_error)?;
    if let Some((name, digest)) = sources {
        crate::sources::bundle::check_release_sidecar(
            &staged.join(format!("{name}.sources")),
            digest,
        )?;
    }
    let dest = releases.join(ofuda.to_hex());
    let pointer = target.join("release");
    let previous = current(&pointer, &releases).map_err(io_error)?;
    let installed = match fs::symlink_metadata(&dest) {
        Ok(_) => false,
        Err(e) if e.kind() == io::ErrorKind::NotFound => {
            fs::rename(staged, &dest).map_err(io_error)?;
            true
        }
        Err(e) => return Err(io_error(e)),
    };
    let _generation = Directory::open(&dest).map_err(io_error)?;
    if installed && id(&open_stage(&dest).map_err(io_error)?).map_err(io_error)? != stage_id {
        return Err("installed generation no longer names the staged directory"
            .to_owned()
            .into());
    }
    let actual = inventory(&dest).map_err(io_error)?;
    if let Some(path) = expected
        .keys()
        .chain(actual.keys())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .find(|k| expected.get(*k) != actual.get(*k))
    {
        return Err(PublishError::Divergent {
            generation: dest,
            path: path.clone(),
            difference: Difference::Content,
        });
    }
    // Git executable modes live in named streams on NTFS. The source checker
    // authenticates those in the installed sidecar as well as the regular bytes.
    if let Some((name, digest)) = sources {
        crate::sources::bundle::check_release_sidecar(
            &dest.join(format!("{name}.sources")),
            digest,
        )?;
    }
    if !installed {
        fs::remove_dir_all(staged).map_err(io_error)?;
    }
    if previous.as_ref() != Some(&dest) {
        switch(&pointer, ofuda).map_err(io_error)?;
        prune(&releases, &dest, previous.as_deref());
    }
    Ok(dest)
}

// Renaming before deletion keeps a partially removed tree out of the digest
// namespace. An open executable can delay either operation until a later switch.
fn prune(releases: &Path, current: &Path, previous: Option<&Path>) {
    let Ok(entries) = fs::read_dir(releases) else {
        return;
    };
    for entry in entries.flatten() {
        let name = entry.file_name();
        let path = entry.path();
        if path == current || Some(path.as_path()) == previous {
            continue;
        }
        if super::is_generation_name(&name) {
            let retired = releases.join(format!(".retired-{}", name.to_string_lossy()));
            if fs::rename(&path, &retired).is_ok() {
                let _ = fs::remove_dir_all(retired);
            }
        } else if name
            .to_str()
            .and_then(|s| s.strip_prefix(".retired-"))
            .is_some_and(|n| super::is_generation_name(n.as_ref()))
        {
            let _ = fs::remove_dir_all(path);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::native::WorkDir;
    use crate::release::publish;

    fn stage(parent: &Path, byte: u8) -> PathBuf {
        let dir = parent.join("staging");
        fs::create_dir(&dir).unwrap();
        fs::create_dir(dir.join("p.evidence")).unwrap();
        fs::write(dir.join("p.exe"), [byte]).unwrap();
        fs::write(dir.join("p.evidence/object"), [byte; 2]).unwrap();
        dir
    }

    #[test]
    fn current_generation_switch_retains_previous_and_refuses_damaged_generations() {
        let work = WorkDir::create(&std::env::temp_dir()).unwrap();
        let target = work.path();
        let pointer = target.join("release");
        let first = publish(target, &stage(target, 1), &Digest([1; 32])).unwrap();
        let second = publish(target, &stage(target, 2), &Digest([2; 32])).unwrap();
        assert_eq!(
            fs::read_to_string(&pointer).unwrap(),
            format!("{}\n", Digest([2; 32]).to_hex())
        );
        assert_eq!(fs::read(first.join("p.exe")).unwrap(), [1]);
        assert_eq!(
            publish(target, &stage(target, 2), &Digest([2; 32])).unwrap(),
            second
        );
        let third = publish(target, &stage(target, 3), &Digest([3; 32])).unwrap();
        assert!(!first.exists());
        assert_eq!(fs::read(second.join("p.exe")).unwrap(), [2]);
        fs::write(second.join("p.exe"), [8]).unwrap();
        let error = publish(target, &stage(target, 2), &Digest([2; 32])).unwrap_err();
        assert!(error.contains("p.exe"), "{error}");
        assert_eq!(
            current(&pointer, &target.join("releases")).unwrap(),
            Some(third)
        );
        assert_eq!(fs::read(second.join("p.exe")).unwrap(), [8]);
    }

    #[test]
    fn open_reader_of_an_obsolete_generation_does_not_block_publication() {
        let work = WorkDir::create(&std::env::temp_dir()).unwrap();
        let target = work.path();
        let first = publish(target, &stage(target, 1), &Digest([1; 32])).unwrap();
        let mut held = regular(&first.join("p.exe")).unwrap();
        let second = publish(target, &stage(target, 2), &Digest([2; 32])).unwrap();
        let third = publish(target, &stage(target, 3), &Digest([3; 32])).unwrap();
        assert_eq!(
            current(&target.join("release"), &target.join("releases")).unwrap(),
            Some(third)
        );
        assert!(second.join("p.evidence/object").is_file());
        let mut bytes = Vec::new();
        held.read_to_end(&mut bytes).unwrap();
        assert_eq!(bytes, [1]);
        drop(held);
        publish(target, &stage(target, 4), &Digest([4; 32])).unwrap();
        assert!(!first.exists());
        assert!(!target
            .join("releases")
            .join(format!(".retired-{}", Digest([1; 32]).to_hex()))
            .exists());
    }

    #[test]
    fn multiply_linked_files_and_redirected_pointers_are_refused_before_switch() {
        let work = WorkDir::create(&std::env::temp_dir()).unwrap();
        let target = work.path();
        let dir = stage(target, 1);
        fs::hard_link(dir.join("p.exe"), target.join("other")).unwrap();
        assert!(publish(target, &dir, &Digest([1; 32]))
            .unwrap_err()
            .contains("hard link"));
        assert!(!target.join("release").exists());
        fs::remove_file(target.join("other")).unwrap();
        fs::write(target.join("release"), b"..\\outside\n").unwrap();
        assert!(publish(target, &dir, &Digest([1; 32]))
            .unwrap_err()
            .contains("digest"));
        assert!(dir.is_dir());
    }
}
