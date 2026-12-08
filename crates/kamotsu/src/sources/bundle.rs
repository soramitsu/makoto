//! Portable, self-contained source bundles. The source lock names the expected full
//! acquisition digest of each object. Verification rechecks all of the acquired bytes.
use super::{commands::result, objects, store, SourceLock, LOCK_FILE};
use crate::commands::Ctx;
use crate::{package, Package};
use makoto_base::Digest;
use serde_json::json;
use std::collections::BTreeSet;
use std::fs;
use std::io::ErrorKind;
use std::path::Path;

fn directory(path: &Path) -> Result<(), String> {
    let meta = fs::symlink_metadata(path)
        .map_err(|e| format!("cannot inspect {}: {e}", path.display()))?;
    if !meta.is_dir() {
        return Err(format!(
            "expected a source bundle directory at {}",
            path.display()
        ));
    }
    Ok(())
}

fn require_pinned(lock: &SourceLock) -> Result<(), String> {
    if lock.is_editable() {
        return Err("source bundles require a fully pinned root (lock format 1 or 2); format 3 contains editable packages".into());
    }
    Ok(())
}

fn read_pinned_lock(dir: &Path) -> Result<SourceLock, String> {
    let lock = SourceLock::read_at(dir)?
        .ok_or_else(|| format!("missing {}", dir.join(LOCK_FILE).display()))?;
    require_pinned(&lock)?;
    lock.check_layout(dir)?;
    Ok(lock)
}

/// Use only objects shipped inside this bundle. A verifier must never fill gaps from a
/// user's source store, Git configuration, original repository or network.
fn read_lock(dir: &Path, expected: Option<Digest>) -> Result<SourceLock, String> {
    directory(dir)?;
    let lock = read_pinned_lock(dir)?;
    let actual = lock.digest()?;
    if let Some(expected) = expected {
        if expected != actual {
            return Err(format!(
                "source lock mismatch: expected {expected}, found {actual}"
            ));
        }
    }
    let objects = store(dir);
    directory(&objects)?;
    let mut names: BTreeSet<_> = lock
        .packages
        .values()
        .map(|pin| pin.sha256.as_str())
        .collect();
    for entry in fs::read_dir(&objects).map_err(|e| e.to_string())? {
        let entry = entry.map_err(|e| e.to_string())?;
        let name = entry.file_name();
        if !name.to_str().is_some_and(|s| names.remove(s)) {
            return Err(format!(
                "unexpected source object {}",
                entry.path().display()
            ));
        }
    }
    if let Some(missing) = names.first() {
        return Err(format!("missing bundled source object {missing}"));
    }
    Ok(lock)
}

pub(crate) fn load(dir: &Path, expected: Option<Digest>) -> Result<Package, String> {
    let lock = read_lock(dir, expected)?;
    package::load_from_sources(&lock, dir, None)
        .map_err(|err| err.diagnostics.render(&err.map))
}

/// Authenticate the staged sidecar's lock, tracked bytes and manifest edges
/// against the source lock digest from the release's Ofuda.
pub(crate) fn check_release_sidecar(dir: &Path, expected: Digest) -> Result<(), String> {
    let lock = read_lock(dir, Some(expected))?;
    lock.checked_graph(&store(dir), None)
        .map(|_| ())
        .map_err(|err| err.diagnostics.render(&err.map))
}

/// Prepare a complete new directory, then publish it in one rename. The supplied lock
/// was already captured by the build, so a simultaneous update cannot change the release.
pub(crate) fn write(lock: &SourceLock, source_store: &Path, dest: &Path) -> Result<(), String> {
    require_pinned(lock)?;
    let parent = dest
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let stage = crate::native::WorkDir::create(parent)
        .map_err(|e| format!("cannot stage {}: {e}", dest.display()))?;
    let bundle = stage.path().join("bundle");
    let staged_objects = store(&bundle);
    fs::create_dir_all(&staged_objects).map_err(|e| e.to_string())?;
    for (name, pin) in &lock.packages {
        let object = objects::load(source_store, name, pin)?;
        object.write_to(&staged_objects.join(&pin.sha256))?;
    }
    fs::write(bundle.join(LOCK_FILE), lock.bytes()?).map_err(|e| e.to_string())?;
    // Check declared edges as well as object digests. Source-only exports also work
    // before the root can compile or its proofs can be completed.
    lock.graph(&staged_objects, &bundle)?;
    // On Windows rename refuses to replace an existing directory, including an empty one.
    #[cfg(windows)]
    let _guard = crate::windows_fs::Directory::open(parent).map_err(|e| e.to_string())?;
    #[cfg(unix)]
    let guard = fs::File::open(parent).map_err(|e| e.to_string())?;
    #[cfg(unix)]
    guard.lock().map_err(|e| e.to_string())?;
    match fs::symlink_metadata(dest) {
        Ok(_) => {
            return Err(format!(
                "bundle destination already exists: {}",
                dest.display()
            ))
        }
        Err(e) if e.kind() == ErrorKind::NotFound => (),
        Err(e) => return Err(e.to_string()),
    }
    fs::rename(&bundle, dest).map_err(|e| format!("cannot publish bundle {}: {e}", dest.display()))
}

pub fn export(ctx: &Ctx, dest: &Path) -> i32 {
    result(
        ctx,
        (|| {
            let lock = read_pinned_lock(&ctx.root)?;
            write(&lock, &store(&ctx.root), dest)?;
            let digest = lock.digest()?;
            ctx.reporter.status(
                "Kamotsu",
                format!(
                    "exported {} source packages for {} to {} ({digest})",
                    lock.packages.len(),
                    lock.root,
                    dest.display()
                ),
            );
            ctx.reporter.record("source-bundle", json!({"root":lock.root,"directory":dest,"source_lock":digest,"packages":lock.packages.len()}));
            Ok(())
        })(),
    )
}

pub fn verify(ctx: &Ctx, dir: &Path, expected: Option<Digest>) -> i32 {
    result(
        ctx,
        (|| {
            let pkg = load(dir, expected)?;
            let lock = pkg
                .source_lock
                .as_ref()
                .ok_or("bundle is missing its source lock")?;
            let core = pkg.program().digest().map_err(|e| e.to_string())?;
            let digest = lock.digest()?;
            ctx.reporter.status("Kamotsu", format!("checked {} source packages for {} ({digest}); {} linked files, tree {}, Core {core}", lock.packages.len(), pkg.name(), pkg.inventory.files.len(), pkg.inventory.tree));
            ctx.reporter.record("source-bundle-check", json!({"root":pkg.name(),"source_lock":digest,"packages":lock.packages.len(),"linked_tree":pkg.inventory.tree,"files":pkg.inventory.files.len(),"core":core}));
            Ok(())
        })(),
    )
}
