//! Source locks bind rooted graphs to exact, independently verified Git objects.

pub(crate) mod bounds;
pub mod bundle;
pub mod commands;
mod lock;
pub(crate) mod objects;
mod registry;

pub(crate) use lock::{RegistrySelection, SourceLock};
use std::path::{Path, PathBuf};

pub(crate) const LOCK_FILE: &str = "Kamotsu.sources.lock";

/// Both a local acquisition directory and a relocated bundle own their object collection.
pub(crate) fn store(control: &Path) -> PathBuf {
    control.join("objects")
}

/// Canonicalize once so the caller opens the same directory checked here.
pub(crate) fn check_editable_path(control: &Path, path: &Path) -> Result<PathBuf, String> {
    let root = control.canonicalize()
        .map_err(|e| format!("cannot open {}: {e}", control.display()))?;
    let resolved = path.canonicalize()
        .map_err(|e| format!("cannot resolve {}: {e}", path.display()))?;
    if resolved == root.join(LOCK_FILE) || resolved.starts_with(store(&root)) {
        return Err(format!("{} selects reserved source control path {}", path.display(), resolved.display()));
    }
    Ok(resolved)
}

pub(crate) fn check_store(store: &Path) -> Result<(), String> {
    inspect_store(store, true)
}

fn inspect_store(path: &Path, required: bool) -> Result<(), String> {
    match path.symlink_metadata() {
        Ok(meta) if meta.is_dir() => Ok(()),
        Ok(_) => Err(format!("expected an ordinary object store directory at {}", path.display())),
        Err(e) if !required && e.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(e) => Err(format!("cannot inspect {}: {e}", path.display())),
    }
}

pub(crate) fn check_existing_store(control: &Path) -> Result<(), String> {
    inspect_store(&store(control), false)
}

pub(crate) fn ensure_store(control: &Path) -> Result<(), String> {
    let store = store(control);
    match std::fs::create_dir(&store) {
        Ok(()) => Ok(()),
        Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => check_store(&store),
        Err(e) => Err(format!("cannot create {}: {e}", store.display())),
    }
}

/// Whether the control directory holds a format 3 lock. Its update may name no package
/// when the editable manifests ask for something the lock does not record.
pub fn has_editable_lock(control: &Path) -> bool {
    matches!(SourceLock::read_optional(control), Ok(Some(lock)) if lock.is_editable())
}
