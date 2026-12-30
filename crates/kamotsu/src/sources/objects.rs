//! Exact source acquisition. Git is used only by an explicit fetch. The store and
//! exported trees use the tracked-file digest defined by `libraries/checkout.py`.
use crate::native::WorkDir;
use serde::{Deserialize, Serialize};
use sha2::{Digest as _, Sha256};
use std::collections::BTreeMap;
use std::ffi::{OsStr, OsString};
use std::fs::{self, File};
use std::io::{self, BufRead, BufReader, Read, Write};
#[cfg(unix)]
use std::os::unix::ffi::OsStringExt;
#[cfg(unix)]
use std::os::unix::fs::{MetadataExt, PermissionsExt};
use std::path::Path;
use std::process::{Command, Stdio};

type Result<T> = std::result::Result<T, String>;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Pin {
    pub url: String,
    pub revision: String,
    pub sha256: String,
}

fn hex_id(value: &str, size: usize) -> bool {
    value.len() == size
        && value
            .bytes()
            .all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c))
}

impl Pin {
    pub fn validate(&self, name: &str) -> Result<()> {
        if !ofuda::names::is_package_name(name) {
            return Err(format!("invalid pinned package name {name:?}"));
        }
        let valid = self
            .url
            .strip_prefix("https://github.com/")
            .and_then(|s| s.split_once('/'))
            .is_some_and(|(owner, repo)| {
                !owner.is_empty()
                    && owner
                        .bytes()
                        .all(|c| c.is_ascii_alphanumeric() || c == b'-')
                    && repo
                        .as_bytes()
                        .first()
                        .is_some_and(|c| c.is_ascii_alphanumeric() || matches!(c, b'-' | b'_'))
                    && repo
                        .bytes()
                        .all(|c| c.is_ascii_alphanumeric() || matches!(c, b'.' | b'-' | b'_'))
            });
        if !valid || !hex_id(&self.revision, 40) || !hex_id(&self.sha256, 64) {
            return Err(format!("{name} needs an HTTPS GitHub origin, a full lowercase Git commit ID and a tracked-file SHA-256"));
        }
        Ok(())
    }
}

/// A patch that `libraries/checkout.py` applies to the pinned upstream tree when it
/// exports a package. `sha256` is the tracked-file digest of the patched tree.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Overlay {
    patch: String,
    patch_sha256: String,
    sha256: String,
}

impl Overlay {
    fn validate(&self, table: &str, name: &str) -> Result<()> {
        let patch = self.patch.strip_suffix(".patch").is_some_and(|stem| {
            !stem.is_empty()
                && stem
                    .bytes()
                    .all(|c| c.is_ascii_alphanumeric() || matches!(c, b'-' | b'_'))
        });
        if !patch || !hex_id(&self.patch_sha256, 64) || !hex_id(&self.sha256, 64) {
            return Err(format!("[{table}.{name}] needs a .patch file name, its SHA-256 and the SHA-256 of the patched tree"));
        }
        Ok(())
    }
}

/// The export tables follow the rules of `libraries/checkout.py`. They are checked so
/// that a misspelled entry is refused, but only that script applies them. Fetches and
/// bundles always use the upstream revision and digest in `libraries`.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Catalog {
    libraries: BTreeMap<String, Pin>,
    #[serde(default)]
    release: BTreeMap<String, Overlay>,
    /// Replaces the release patch of the same library in a services export.
    #[serde(default)]
    services: BTreeMap<String, Overlay>,
    /// Digests of complete services exports, by root package.
    #[serde(default)]
    linked_services: BTreeMap<String, String>,
}

impl Catalog {
    fn validate(&self) -> Result<()> {
        if self.libraries.is_empty() {
            return Err("source catalog has no packages".into());
        }
        for (name, pin) in &self.libraries {
            pin.validate(name)?;
        }
        let pinned = |table: &str, name: &str| {
            if self.libraries.contains_key(name) {
                Ok(())
            } else {
                Err(format!("{table} entry {name:?} has no [libraries] pin"))
            }
        };
        for (table, overlays) in [("release", &self.release), ("services", &self.services)] {
            for (name, overlay) in overlays {
                pinned(table, name)?;
                overlay.validate(table, name)?;
            }
        }
        for (name, digest) in &self.linked_services {
            pinned("linked_services", name)?;
            if self.release.contains_key(name) || self.services.contains_key(name) {
                return Err(format!(
                    "linked_services entry {name} also has a release or services patch"
                ));
            }
            if !hex_id(digest, 64) {
                return Err(format!("linked_services entry {name} needs a SHA-256"));
            }
        }
        Ok(())
    }
}

/// Read the upstream pins. Patches for release and services exports are never applied here.
pub(crate) fn catalog(path: &Path) -> Result<BTreeMap<String, Pin>> {
    let bytes = regular(path)?.0;
    let text = std::str::from_utf8(&bytes).map_err(|e| e.to_string())?;
    let catalog: Catalog = toml::from_str(text).map_err(|e| format!("{}: {e}", path.display()))?;
    catalog.validate()?;
    Ok(catalog.libraries)
}

#[derive(Debug)]
struct Blob {
    executable: bool,
    contents: ofuda::inventory::SnapshotFile,
}

/// Keys are complete raw Unix paths in Git index (bytewise) order. PathBuf's component
/// ordering would, for instance, misorder `a.txt` with respect to `a/x`.
#[derive(Debug, Default)]
pub(crate) struct Object {
    files: BTreeMap<OsString, Blob>,
}

fn error(path: &Path, err: io::Error) -> String {
    format!("{}: {err}", path.display())
}

/// Open the leaf itself. The reader inspects the descriptor before consuming bytes.
pub(super) fn open_input(path: &Path) -> io::Result<File> {
    #[cfg(unix)]
    {
        use rustix::fs::{open, Mode, OFlags};
        let flags = OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC | OFlags::NOCTTY;
        Ok(File::from(open(path, flags, Mode::empty())?))
    }
    #[cfg(windows)]
    crate::windows_fs::regular(path)
}

#[cfg(unix)]
pub(super) fn regular(path: &Path) -> Result<(Vec<u8>, bool)> {
    let meta = fs::symlink_metadata(path).map_err(|e| error(path, e))?;
    if !meta.is_file() {
        return Err(format!("expected a regular file at {}", path.display()));
    }
    let file = open_input(path).map_err(|e| error(path, e))?;
    let opened = file.metadata().map_err(|e| error(path, e))?;
    if (opened.dev(), opened.ino(), opened.len()) != (meta.dev(), meta.ino(), meta.len()) {
        return Err(format!(
            "{} changed while opening the source",
            path.display()
        ));
    }
    let bytes = ofuda::inventory::read_regular(&file).map_err(|e| error(path, e))?;
    Ok((bytes, opened.mode() & 0o100 != 0))
}

// NTFS has no POSIX executable bit. Keep the Git mode on exported executable
// blobs in an alternate stream; the pinned digest authenticates this bit along
// with the bytes when we read an exported tree again.
#[cfg(windows)]
fn git_mode_stream(path: &Path) -> std::path::PathBuf {
    let mut stream = path.as_os_str().to_owned();
    stream.push(":makoto.git-mode");
    stream.into()
}

#[cfg(windows)]
pub(super) fn regular(path: &Path) -> Result<(Vec<u8>, bool)> {
    let file = open_input(path).map_err(|e| error(path, e))?;
    let bytes = ofuda::inventory::read_regular(&file).map_err(|e| error(path, e))?;
    let executable = match File::open(git_mode_stream(path)) {
        Ok(mode) => {
            let mut data = Vec::new();
            mode.take(7).read_to_end(&mut data).map_err(|e| error(path, e))?;
            if data != b"100755" { return Err(format!("invalid tracked executable mode at {}", path.display())); }
            true
        }
        Err(e) if e.kind() == io::ErrorKind::NotFound => false,
        Err(e) => return Err(error(path, e)),
    };
    Ok((bytes, executable))
}

fn check_path(name: &OsStr) -> Result<()> {
    #[cfg(windows)]
    for component in name.to_str().ok_or("unrepresentable tracked path")?.split('/') {
        crate::windows_fs::check_component(component).map_err(|e| e.to_string())?;
    }
    let raw = name.as_encoded_bytes();
    if raw.contains(&b'\\')
        || raw
            .split(|b| *b == b'/')
            .any(|p| p.is_empty() || p == b"." || p == b".." || p.eq_ignore_ascii_case(b".git"))
    {
        return Err(format!("invalid tracked path {name:?}"));
    }
    Ok(())
}

impl Object {
    /// Source modules and auxiliary generator files must come from the very
    /// same rehashed Git object. The logical directory need not exist.
    pub(crate) fn node(&self, name: &str) -> Result<crate::package::graph::Node> {
        crate::package::graph::Node::from_snapshot(Path::new(name), self.snapshot()?, |path| {
            self.files
                .get(OsStr::new(path))
                .map(|blob| blob.contents.bytes().to_vec())
                .ok_or_else(|| {
                    format!("pinned package `{name}` lacks declared generator file `{path}`")
                })
        })
        .map_err(|err| err.diagnostics.render(&err.map))
    }

    fn digest(&self) -> String {
        let mut hash = Sha256::new();
        for (name, blob) in &self.files {
            hash.update(if blob.executable {
                b"100755 "
            } else {
                b"100644 "
            });
            hash.update(name.as_encoded_bytes());
            hash.update([0]);
            hash.update(Sha256::digest(blob.contents.bytes()));
        }
        format!("{:x}", hash.finalize())
    }

    fn verify(&self, name: &str, pin: &Pin) -> Result<()> {
        let actual = self.digest();
        if actual != pin.sha256 {
            return Err(format!(
                "tracked-file SHA-256 mismatch for {name} at {}: expected {}, found {actual}",
                pin.revision, pin.sha256
            ));
        }
        let parsed = self.manifest(name)?;
        if parsed.name != name {
            return Err(format!("expected package {name}, found {}", parsed.name));
        }
        Ok(())
    }

    pub(super) fn manifest(&self, name: &str) -> Result<ofuda::Manifest> {
        let manifest = self
            .files
            .get(OsStr::new("Kamotsu.toml"))
            .ok_or_else(|| format!("{name} has no Kamotsu.toml"))?;
        let text = std::str::from_utf8(manifest.contents.bytes())
            .map_err(|e| format!("{name}/Kamotsu.toml: {e}"))?;
        ofuda::parse_manifest(text, makoto_base::FileId(0)).map_err(|d| {
            format!(
                "{name}/Kamotsu.toml: {}",
                d.render(&makoto_base::SourceMap::new())
            )
        })
    }

    /// The verified manifest text, for diagnostics that cite a declaration's line.
    pub(super) fn manifest_text(&self) -> Option<&str> {
        self.files
            .get(OsStr::new("Kamotsu.toml"))
            .and_then(|blob| std::str::from_utf8(blob.contents.bytes()).ok())
    }

    /// Select candidate source bytes from the same file buffers whose digest was checked.
    /// Snapshot::from_files enforces source naming and role rules on all candidates.
    pub fn snapshot(&self) -> Result<ofuda::Snapshot> {
        let mut files = Vec::new();
        let mut lock = None;
        for (name, file) in &self.files {
            let parts: Vec<_> = name.as_encoded_bytes().split(|b| *b == b'/').collect();
            let first = parts[0];
            let listed_components = match first {
                b"src" => 2,
                b"proofs" => 3,
                _ => 0,
            };
            for part in parts.iter().take(listed_components) {
                if std::str::from_utf8(part).is_err() {
                    return Err(format!("source directory entry {name:?} is not UTF-8"));
                }
            }
            let reserved = [
                b"Kamotsu.toml".as_slice(),
                b"Kotowari.toml",
                b"Kamotsu.lock",
                b"src",
                b"proofs",
            ];
            if let Some(want) = reserved.iter().find(|s| s.eq_ignore_ascii_case(first)) {
                if *want != first || matches!(first, b"src" | b"proofs") == (parts.len() == 1) {
                    return Err(format!("invalid package input {name:?}"));
                }
            }
            if first == b"Kamotsu.lock" {
                lock = Some(file.contents.clone());
                continue;
            }
            let candidates = match parts.as_slice() {
                [b"Kamotsu.toml" | b"Kotowari.toml"] => true,
                [b"src", src, rest @ ..] if src.to_ascii_lowercase().ends_with(b".mkt") => {
                    if !rest.is_empty() {
                        return Err(format!("expected a regular module file at {name:?}"));
                    }
                    true
                }
                [b"proofs", leaf] => leaf.to_ascii_lowercase().ends_with(b".proof"),
                [b"proofs", _, script, rest @ ..]
                    if script.to_ascii_lowercase().ends_with(b".proof") =>
                {
                    if !rest.is_empty() {
                        return Err(format!("expected a regular proof script at {name:?}"));
                    }
                    true
                }
                _ => false,
            };
            if candidates {
                let path = name
                    .to_str()
                    .ok_or_else(|| format!("source path {name:?} is not UTF-8"))?;
                files.push((path.to_owned(), file.contents.clone()));
            }
        }
        if !self.files.keys().any(|p| p.as_encoded_bytes().starts_with(b"src/")) {
            return Err("pinned package has no tracked src directory".into());
        }
        ofuda::Snapshot::from_shared(files, lock)
            .map_err(|d| d.render(&makoto_base::SourceMap::new()))
    }

    /// Materialize every tracked byte and Git mode. Only create a previously absent tree.
    pub fn write_to(&self, directory: &Path) -> Result<()> {
        fs::create_dir(directory).map_err(|e| error(directory, e))?;
        let write = || -> Result<()> {
            for (name, blob) in &self.files {
                let path = directory.join(name);
                fs::create_dir_all(path.parent().expect("inside object"))
                    .map_err(|e| error(&path, e))?;
                let mut output = File::create_new(&path).map_err(|e| error(&path, e))?;
                output.write_all(blob.contents.bytes()).map_err(|e| error(&path, e))?;
                #[cfg(windows)]
                if blob.executable {
                    fs::write(git_mode_stream(&path), b"100755").map_err(|e| error(&path, e))?;
                }
                #[cfg(unix)]
                output
                    .set_permissions(fs::Permissions::from_mode(if blob.executable {
                        0o755
                    } else {
                        0o644
                    }))
                    .map_err(|e| error(&path, e))?;
            }
            Ok(())
        };
        let result = write();
        if result.is_err() {
            let _ = fs::remove_dir_all(directory);
        }
        result
    }
}

#[cfg(windows)]
fn open_source_directory(path: &Path) -> io::Result<crate::windows_fs::Directory> {
    // The winning rename can make a pinned tree visible before Windows closes
    // its DELETE handle. Keep denying delete sharing throughout the scan.
    // Only retry that transient conflict, repeating every ancestor check.
    const ERROR_SHARING_VIOLATION: i32 = 32;
    for delay in [1, 2, 4, 8, 16, 32, 64, 128, 256] {
        match crate::windows_fs::Directory::open(path) {
            Err(e) if e.raw_os_error() == Some(ERROR_SHARING_VIOLATION) => {
                std::thread::sleep(std::time::Duration::from_millis(delay));
            }
            result => return result,
        }
    }
    crate::windows_fs::Directory::open(path)
}

pub(crate) fn read_directory(directory: &Path, name: &str, pin: &Pin) -> Result<Object> {
    pin.validate(name)?;
    fn collect(root: &Path, dir: &Path, object: &mut Object) -> Result<()> {
        #[cfg(windows)]
        let _directory = open_source_directory(dir).map_err(|e| error(dir, e))?;
        if !fs::symlink_metadata(dir)
            .map_err(|e| error(dir, e))?
            .is_dir()
        {
            return Err(format!("expected directory at {}", dir.display()));
        }
        for entry in fs::read_dir(dir).map_err(|e| error(dir, e))? {
            let entry = entry.map_err(|e| error(dir, e))?;
            let path = entry.path();
            let name = path.strip_prefix(root).expect("inside object").as_os_str();
            #[cfg(windows)]
            let portable = name.to_str().ok_or("unrepresentable tracked path")?.replace('\\', "/");
            #[cfg(windows)]
            let name = OsStr::new(&portable);
            check_path(name)?;
            if entry.file_type().map_err(|e| error(&path, e))?.is_dir() {
                collect(root, &path, object)?;
            } else {
                let (bytes, executable) = regular(&path)?;
                object
                    .files
                    .insert(name.to_owned(), Blob { contents: bytes.into(), executable });
            }
        }
        Ok(())
    }
    let mut object = Object::default();
    collect(directory, directory, &mut object)?;
    object.verify(name, pin)?;
    Ok(object)
}

pub(crate) fn load(store: &Path, name: &str, pin: &Pin) -> Result<Object> {
    pin.validate(name)?;
    read_directory(&store.join(&pin.sha256), name, pin)
        .map_err(|e| format!("cannot load pinned {name} ({}): {e}", pin.sha256))
}

fn git(repo: &Path, online: bool) -> Command {
    let mut c = Command::new("git");
    // Ignore inherited Git repository/transport settings. A local partial-clone must
    // never lazily contact its promisor, and local replace refs cannot change a pin.
    for (name, _) in std::env::vars_os().filter(|(n, _)| n.as_encoded_bytes().starts_with(b"GIT_")) {
        c.env_remove(name);
    }
    c.env("GIT_CONFIG_NOSYSTEM", "1")
        .env("GIT_CONFIG_GLOBAL", "/dev/null")
        .env("GIT_NO_REPLACE_OBJECTS", "1")
        .env("GIT_NO_LAZY_FETCH", "1")
        .env("GIT_TERMINAL_PROMPT", "0")
        .env("GIT_ALLOW_PROTOCOL", if online { "https" } else { "" })
        .args([
            "--no-optional-locks",
            "-c",
            "http.followRedirects=false",
            "-c",
            "core.hooksPath=/dev/null",
        ])
        .arg("-C")
        .arg(repo);
    c
}

fn run(command: &mut Command) -> Result<Vec<u8>> {
    let out = command
        .output()
        .map_err(|e| format!("cannot execute git: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "git failed: {}",
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    Ok(out.stdout)
}

/// Read the exact commit's regular blobs with one Git process, independent of worktree
/// edits, smudge filters, export-ignore attributes and the index's current contents.
fn from_git(repo: &Path, name: &str, pin: &Pin) -> Result<Object> {
    let missing = |error: String| {
        format!("pinned source {name} ({}) must be acquired from a complete Git checkout or with --online: {error}", pin.revision)
    };
    let kind = run(git(repo, false).args(["cat-file", "-t", &pin.revision])).map_err(&missing)?;
    if kind != b"commit\n" {
        return Err(format!("{} is not a Git commit", pin.revision));
    }
    let tree = run(git(repo, false).args(["ls-tree", "-r", "-z", "--full-tree", &pin.revision]))
        .map_err(&missing)?;
    let mut child = git(repo, false)
        .args(["cat-file", "--batch"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .map_err(|e| format!("cannot start git cat-file: {e}"))?;
    let mut input = child.stdin.take().expect("piped input");
    let mut output = BufReader::new(child.stdout.take().expect("piped output"));
    let read = || -> Result<Object> {
        let mut object = Object::default();
        for entry in tree.split(|b| *b == 0).filter(|s| !s.is_empty()) {
            let tab = entry
                .iter()
                .position(|b| *b == b'\t')
                .ok_or("invalid Git tree record")?;
            #[cfg(windows)]
            let name = OsString::from(std::str::from_utf8(&entry[tab + 1..]).map_err(|_| "tracked path is not representable on Windows")?);
            #[cfg(unix)]
            let name = OsString::from_vec(entry[tab + 1..].to_vec());
            check_path(&name)?;
            let metadata = std::str::from_utf8(&entry[..tab])
                .map_err(|_| "invalid Git file metadata")?
                .split(' ')
                .collect::<Vec<_>>();
            let [mode @ ("100755" | "100644"), "blob", id] = metadata.as_slice() else {
                return Err(format!("expected a regular Git blob at {name:?}"));
            };
            if !hex_id(id, 40) {
                return Err("invalid Git blob ID".into());
            }
            writeln!(input, "{id}").map_err(|e| e.to_string())?;
            let mut header = String::new();
            output.read_line(&mut header).map_err(|e| e.to_string())?;
            if header.trim_end() == format!("{id} missing") {
                return Err(missing(format!("missing Git blob {id}")));
            }
            let prefix = format!("{id} blob ");
            let len: usize = header
                .trim_end()
                .strip_prefix(&prefix)
                .and_then(|s| s.parse().ok())
                .ok_or("invalid Git blob response")?;
            let mut bytes = Vec::new();
            let received = output
                .by_ref()
                .take(len as u64)
                .read_to_end(&mut bytes)
                .map_err(|e| e.to_string())?;
            let mut newline = [0];
            output.read_exact(&mut newline).map_err(|e| e.to_string())?;
            if received != len || newline != [b'\n'] {
                return Err("truncated Git blob".into());
            }
            if object
                .files
                .insert(
                    name,
                    Blob {
                        executable: *mode == "100755",
                        contents: bytes.into(),
                    },
                )
                .is_some()
            {
                return Err("duplicate tracked Git path".into());
            }
        }
        object.verify(name, pin)?;
        Ok(object)
    }();
    drop(input);
    drop(output);
    let status = child.wait().map_err(|e| e.to_string())?;
    if !status.success() && read.is_ok() {
        return Err(format!("git cat-file exited {status}"));
    }
    read
}

pub(crate) fn fetch(
    store: &Path,
    name: &str,
    pin: &Pin,
    local: Option<&Path>,
    online: bool,
) -> Result<Object> {
    pin.validate(name)?;
    let dest = store.join(&pin.sha256);
    match fs::symlink_metadata(&dest) {
        Ok(_) => return load(store, name, pin),
        Err(e) if e.kind() == io::ErrorKind::NotFound => {}
        Err(e) => return Err(error(&dest, e)),
    }
    fetch_new(store, name, pin, local, online)
}

/// Introducing an origin or revision requires checking the Git commit even when another
/// pin has already placed identical file bytes in this store.
pub(crate) fn fetch_new(
    store: &Path,
    name: &str,
    pin: &Pin,
    local: Option<&Path>,
    online: bool,
) -> Result<Object> {
    pin.validate(name)?;
    let dest = store.join(&pin.sha256);
    let stage = WorkDir::create(store).map_err(|e| error(store, e))?;
    let checkout = match local {
        Some(repo) => match fs::symlink_metadata(repo) {
            Ok(m)
                if m.is_dir()
                    && fs::symlink_metadata(repo.join(".git"))
                        .is_ok_and(|m| m.is_file() || m.is_dir()) =>
            {
                let origin = run(git(repo, false).args([
                    "config",
                    "--local",
                    "--get",
                    "remote.origin.url",
                ]))?;
                let origin = std::str::from_utf8(&origin)
                    .map_err(|_| "invalid Git origin")?
                    .trim_end();
                if origin.strip_suffix(".git").unwrap_or(origin)
                    != pin.url.strip_suffix(".git").unwrap_or(&pin.url)
                {
                    return Err(format!(
                        "local origin {origin:?} differs from pin {:?} for {name}",
                        pin.url
                    ));
                }
                if online && run(git(repo, false).args(["cat-file", "-e", &pin.revision])).is_err()
                {
                    None
                } else {
                    Some(repo)
                }
            }
            Ok(_) => {
                return Err(format!(
                    "expected an independent Git checkout for {name} at {}",
                    repo.display()
                ))
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => None,
            Err(e) => return Err(error(repo, e)),
        },
        None => None,
    };
    let object = if let Some(repo) = checkout {
        from_git(repo, name, pin)?
    } else if online {
        let repo = stage.path().join("repo");
        run(git(stage.path(), false)
            .args(["init", "--bare", "--object-format=sha1", "--template="])
            .arg(&repo))?;
        run(git(&repo, true).args([
            "fetch",
            "--no-tags",
            "--depth=1",
            "--no-recurse-submodules",
            &pin.url,
            &pin.revision,
        ]))?;
        from_git(&repo, name, pin)?
    } else {
        return Err(format!("pinned source {name} ({}) is missing offline and must be acquired; provide its local Git checkout or pass --online", pin.revision));
    };
    match fs::symlink_metadata(&dest) {
        Ok(_) => return load(store, name, pin),
        Err(e) if e.kind() == io::ErrorKind::NotFound => {}
        Err(e) => return Err(error(&dest, e)),
    }
    let staged = stage.path().join("object");
    object.write_to(&staged)?;
    // Some hosts normalize or fold file names during creation. Check the actual published tree.
    let object = read_directory(&staged, name, pin)?;
    match fs::rename(&staged, &dest) {
        Ok(()) => Ok(object),
        Err(_) if dest.exists() => load(store, name, pin),
        Err(e) => Err(error(&dest, e)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn snapshots_retain_the_verified_buffers_without_copying_them() {
        let mut object = Object::default();
        for path in ["Kamotsu.toml", "Kamotsu.lock", "src/main.mkt", "notes.txt"] {
            object.files.insert(path.into(), Blob {
                contents: path.as_bytes().to_vec().into(), executable: false,
            });
        }
        let snapshot = object.snapshot().unwrap();
        assert_eq!(snapshot.paths().collect::<Vec<_>>(), ["Kamotsu.toml", "src/main.mkt"]);
        assert!(std::ptr::eq(snapshot.get("src/main.mkt").unwrap(),
            object.files[OsStr::new("src/main.mkt")].contents.bytes()));
        assert!(std::ptr::eq(snapshot.lock().unwrap(),
            object.files[OsStr::new("Kamotsu.lock")].contents.bytes()));
        drop(object);
        assert_eq!(snapshot.get("src/main.mkt").unwrap(), b"src/main.mkt");
    }

    #[cfg(unix)]
    #[test]
    fn source_inputs_reject_replaced_links_and_special_files() {
        let dir = WorkDir::create(&std::env::temp_dir()).unwrap();
        let path = dir.path().join("source");
        let link = dir.path().join("alias");
        fs::write(&path, b"test").unwrap();
        std::os::unix::fs::symlink(&path, &link).unwrap();
        assert!(open_input(&link).is_err());
        let fifo = dir.path().join("fifo");
        assert!(Command::new("mkfifo").arg(&fifo).status().unwrap().success());
        assert!(ofuda::inventory::read_regular(&open_input(&fifo).unwrap()).is_err());
    }

    #[test]
    fn the_catalog_of_this_repository_is_readable_and_its_patches_are_checked() {
        let own = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../libraries/sources.toml");
        assert!(catalog(&own).unwrap().contains_key("norito"));

        let dir = WorkDir::create(&std::env::temp_dir()).unwrap();
        let file = dir.path().join("sources.toml");
        let (id, digest) = ("a".repeat(40), "b".repeat(64));
        let read = |rest: &str| {
            fs::write(&file, format!("[libraries.one]\nurl = \"https://github.com/o/one.git\"\nrevision = \"{id}\"\nsha256 = \"{digest}\"\n{rest}")).unwrap();
            catalog(&file).map(|c| c.len())
        };
        let patch = |table: &str, file: &str, digest: &str| format!("[{table}]\npatch = \"{file}\"\npatch_sha256 = \"{digest}\"\nsha256 = \"{digest}\"\n");
        assert_eq!(read(""), Ok(1));
        assert_eq!(read(&patch("release.one", "one-1.patch", &digest)), Ok(1));
        assert_eq!(read(&patch("services.one", "one-1.patch", &digest)), Ok(1));
        for bad in [
            patch("release.two", "two.patch", &digest),
            format!("[linked_services]\ntwo = \"{digest}\"\n"),
            "[linked_services]\none = \"b\"\n".to_string(),
            patch("release.one", "../one.patch", &digest),
            patch("release.one", ".patch", &digest),
            patch("release.one", "one.patch", "b"),
            patch("other.one", "one.patch", &digest),
            patch("release.one", "one.patch", &digest) + "note = \"\"\n",
        ] {
            assert!(read(&bad).is_err(), "{bad}");
        }
    }

    const URL: &str = "https://github.com/example/sample.git";
    // Independent checksum using libraries/checkout.py's index record format.
    const SHA: &str = "28b83cafaebf164ed7be81d72f269af91bb250ef4fc6809402590826b52e969f";
    const MANIFEST: &str = "[package]\nname = \"sample\"\nversion = \"0.1.0\"\nedition = \"2027\"\n[toolchain]\nmakoto = \"0.1.0\"\n";

    fn fixture(temp: &Path) -> Pin {
        let repo = temp.join("sample");
        fs::create_dir(&repo).unwrap();
        run(git(&repo, false).args(["init", "--object-format=sha1", "--template="])).unwrap();
        run(git(&repo, false).args(["remote", "add", "origin", URL])).unwrap();
        fs::create_dir(repo.join("src")).unwrap();
        fs::create_dir(repo.join("tools")).unwrap();
        fs::write(repo.join("Kamotsu.toml"), MANIFEST).unwrap();
        fs::write(repo.join("src/main.mkt"), "fn main() {}\n").unwrap();
        fs::write(repo.join("tools/run"), "#!/bin/sh\n").unwrap();
        #[cfg(unix)]
        fs::set_permissions(repo.join("tools/run"), fs::Permissions::from_mode(0o755)).unwrap();
        fs::write(repo.join("tools.txt"), "not a source\n").unwrap();
        run(git(&repo, false).args(["add", "."])).unwrap();
        #[cfg(windows)]
        run(git(&repo, false).args(["update-index", "--chmod=+x", "tools/run"])).unwrap();
        run(git(&repo, false).args([
            "-c",
            "user.name=Fixture",
            "-c",
            "user.email=test@example.invalid",
            "commit",
            "--no-gpg-sign",
            "-m",
            "source",
        ]))
        .unwrap();
        let revision =
            String::from_utf8(run(git(&repo, false).args(["rev-parse", "HEAD"])).unwrap())
                .unwrap()
                .trim()
                .to_string();
        Pin {
            url: URL.into(),
            revision,
            sha256: SHA.into(),
        }
    }

    #[test]
    #[cfg(windows)]
    fn published_tree_waits_for_rename_handle_without_sharing_delete() {
        use std::os::windows::fs::OpenOptionsExt;
        let temp = WorkDir::create(&std::env::temp_dir()).unwrap();
        let path = temp.path().join("published");
        fs::create_dir(&path).unwrap();
        let rename_handle = || {
            fs::OpenOptions::new()
                .access_mode(0x0001_0000) // DELETE
                .custom_flags(0x0200_0000) // FILE_FLAG_BACKUP_SEMANTICS
                .open(&path)
        };
        let publishing = rename_handle().unwrap();
        assert_eq!(crate::windows_fs::Directory::open(&path).err().unwrap().raw_os_error(), Some(32));
        let finish = std::thread::spawn(move || {
            std::thread::sleep(std::time::Duration::from_millis(25));
            drop(publishing);
        });
        let pinned = open_source_directory(&path).unwrap();
        finish.join().unwrap();
        assert_eq!(rename_handle().unwrap_err().raw_os_error(), Some(32));
        drop(pinned);
        let _released = rename_handle().unwrap();
    }

    #[test]
    fn dirty_checkout_and_parallel_fetch_publish_the_exact_tracked_tree() {
        let temp = WorkDir::create(&std::env::temp_dir()).unwrap();
        let pin = fixture(temp.path());
        let repo = temp.path().join("sample");
        let store = temp.path().join("objects");
        let reference = ofuda::scan(&repo).unwrap();
        fs::write(repo.join("src/main.mkt"), "dirty\n").unwrap();
        fs::write(repo.join("src/untracked.mkt"), "untracked\n").unwrap();
        run(git(&repo, false).args(["add", "."])).unwrap();
        #[cfg(windows)]
        run(git(&repo, false).args(["update-index", "--chmod=+x", "tools/run"])).unwrap();
        std::thread::scope(|scope| {
            let imports: Vec<_> = (0..2)
                .map(|_| scope.spawn(|| fetch(&store, "sample", &pin, Some(&repo), false)))
                .collect();
            for import in imports {
                assert_eq!(
                    import.join().unwrap().unwrap().snapshot().unwrap(),
                    reference
                );
            }
        });
        assert_eq!(fs::read(repo.join("src/main.mkt")).unwrap(), b"dirty\n");
        let fictitious = Pin {
            revision: "1".repeat(40),
            ..pin.clone()
        };
        assert!(fetch_new(&store, "sample", &fictitious, Some(&repo), false).is_err());
        fs::remove_dir_all(&repo).unwrap();
        let relocated = temp.path().join("relocated");
        load(&store, "sample", &pin)
            .unwrap()
            .write_to(&relocated)
            .unwrap();
        assert_eq!(
            read_directory(&relocated, "sample", &pin)
                .unwrap()
                .snapshot()
                .unwrap(),
            reference
        );
        assert_eq!(ofuda::scan(&relocated).unwrap(), reference);
        assert!(load(&store, "sample", &pin)
            .unwrap()
            .write_to(&relocated)
            .is_err());
        #[cfg(windows)]
        fs::remove_file(git_mode_stream(&relocated.join("tools/run"))).unwrap();
        #[cfg(unix)]
        fs::set_permissions(
            relocated.join("tools/run"),
            fs::Permissions::from_mode(0o644),
        )
        .unwrap();
        assert!(read_directory(&relocated, "sample", &pin)
            .unwrap_err()
            .contains("SHA-256 mismatch"));
        fs::write(store.join(SHA).join("tools.txt"), "different readme").unwrap();
        assert!(load(&store, "sample", &pin)
            .unwrap_err()
            .contains("SHA-256 mismatch"));
    }

    #[test]
    fn invalid_pins_and_wrong_local_origin_fail_before_publication() {
        let temp = WorkDir::create(&std::env::temp_dir()).unwrap();
        let pin = fixture(temp.path());
        let store = temp.path().join("objects");
        let repo = temp.path().join("sample");
        for (name, bad) in [
            ("../escape", pin.clone()),
            (
                "sample",
                Pin {
                    sha256: "a".into(),
                    ..pin.clone()
                },
            ),
            (
                "sample",
                Pin {
                    revision: "HEAD".into(),
                    ..pin.clone()
                },
            ),
            (
                "sample",
                Pin {
                    url: "file:///tmp/repo".into(),
                    ..pin.clone()
                },
            ),
            (
                "sample",
                Pin {
                    url: "https://github.com/example/different.git".into(),
                    ..pin.clone()
                },
            ),
            (
                "sample",
                Pin {
                    sha256: "a".repeat(64),
                    ..pin.clone()
                },
            ),
            ("other", pin.clone()),
        ] {
            assert!(fetch(&store, name, &bad, Some(&repo), false).is_err());
        }
        assert!(fetch(&store, "sample", &pin, None, false)
            .unwrap_err()
            .contains("offline"));
        assert!(fs::read_dir(store).unwrap().next().is_none());
    }

    fn read_catalog(text: &str) -> Result<BTreeMap<String, Pin>> {
        let temp = WorkDir::create(&std::env::temp_dir()).unwrap();
        let path = temp.path().join("sources.toml");
        fs::write(&path, text).unwrap();
        catalog(&path)
    }

    fn library(name: &str) -> String {
        format!(
            "[libraries.{name}]\nurl = \"{URL}\"\nrevision = \"{}\"\nsha256 = \"{SHA}\"\n",
            "1".repeat(40)
        )
    }

    fn overlay(table: &str, name: &str) -> String {
        format!(
            "[{table}.{name}]\npatch = \"{name}-11111111-proofs.patch\"\npatch_sha256 = \"{}\"\nsha256 = \"{}\"\n",
            "a".repeat(64),
            "b".repeat(64)
        )
    }

    #[test]
    fn catalog_accepts_export_tables_and_keeps_the_upstream_pins() {
        let plain = library("sample") + &library("root");
        let upstream = read_catalog(&plain).unwrap();
        assert_eq!(upstream["sample"].revision, "1".repeat(40));
        assert_eq!(upstream["sample"].sha256, SHA);
        let linked = format!("[linked_services]\nroot = \"{}\"\n", "c".repeat(64));
        for tables in [
            overlay("release", "sample"),
            overlay("services", "sample"),
            // A services patch can replace a release patch for the same library.
            overlay("release", "sample") + &overlay("services", "sample") + &linked,
        ] {
            assert_eq!(read_catalog(&(plain.clone() + &tables)).unwrap(), upstream);
        }
    }

    #[test]
    fn catalog_refuses_unknown_or_invalid_export_entries() {
        let plain = library("sample");
        let linked = |name: &str, digest: &str| format!("[linked_services]\n{name} = \"{digest}\"\n");
        for table in ["release", "services"] {
            let valid = overlay(table, "sample");
            for (tables, expected) in [
                (valid.clone() + "patch_sha265 = \"\"\n", "unknown field `patch_sha265`"),
                (valid.replace("patch_sha256", "patch_sha265"), "unknown field `patch_sha265`"),
                (format!("[{table}.sample]\npatch = \"a.patch\"\n"), "missing field `patch_sha256`"),
                (overlay(table, "other"), "\"other\" has no [libraries] pin"),
                (valid.replace("sample-1", "../sample-1"), "needs a .patch file name"),
                (valid.replace("sample-11111111-proofs", ""), "needs a .patch file name"),
                (valid.replace("proofs.patch", "proofs.diff"), "needs a .patch file name"),
                (valid.replace(&"a".repeat(64), &"A".repeat(64)), "its SHA-256"),
                (valid.replace(&"b".repeat(64), &"b".repeat(63)), "its SHA-256"),
                (valid.clone() + &linked("sample", SHA), "also has a release or services patch"),
            ] {
                let error = read_catalog(&(plain.clone() + &tables)).unwrap_err();
                assert!(error.contains(expected), "{tables}\n{error}");
            }
        }
        for (tables, expected) in [
            (overlay("releases", "sample"), "unknown field `releases`"),
            (linked("other", SHA), "\"other\" has no [libraries] pin"),
            (linked("sample", "HEAD"), "needs a SHA-256"),
        ] {
            let error = read_catalog(&(plain.clone() + &tables)).unwrap_err();
            assert!(error.contains(expected), "{tables}\n{error}");
        }
        assert!(read_catalog("[libraries]\n").unwrap_err().contains("no packages"));
    }

    #[test]
    fn repository_catalog_yields_every_upstream_pin() {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../libraries/sources.toml");
        let document: toml::Value = fs::read_to_string(&path).unwrap().parse().unwrap();
        let expected: BTreeMap<String, Pin> = document["libraries"].clone().try_into().unwrap();
        assert_eq!(catalog(&path).unwrap(), expected);
        // The release patch must not displace the digest of the tree Git provides.
        assert_ne!(document["release"]["sha2"]["sha256"], document["libraries"]["sha2"]["sha256"]);
    }
}
