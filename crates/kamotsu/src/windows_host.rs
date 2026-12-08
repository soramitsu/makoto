use crate::windows_fs::Directory;
use std::fs::{self, File};
use std::io;

pub(crate) fn ensure_child(parent: &Directory, name: &str) -> io::Result<Directory> {
    match fs::create_dir(parent.path().join(name)) {
        Ok(()) => (),
        Err(e) if e.kind() == io::ErrorKind::AlreadyExists => (),
        Err(e) => return Err(e),
    }
    parent.child(name)
}

// LockFileEx uses byte ranges. Keep the lock on its own file so inventory reads
// and writes can continue while a generator owns the transaction.
pub(crate) fn package_lock(root: &Directory, write: bool) -> io::Result<(Directory, File)> {
    let target = ensure_child(root, "target")?;
    let state = ensure_child(&target, "kamotsu")?;
    let file = crate::release::lock_file(&state.path().join("package.lock"))?;
    if write {
        file.lock()?;
    } else {
        file.lock_shared()?;
    }
    Ok((state, file))
}
