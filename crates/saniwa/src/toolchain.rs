//! Offline provisioning from the installed arm64 macOS distribution and tool-owned sources.
use crate::process::{cli_messages, command, io_error, lake_messages, run, search_path, Scratch};
use crate::{diagnostics, error};
use makoto_base::{digest, to_canonical, Diagnostic, Diagnostics, Digest, DigestKind};
use serde_json::json;
use sha2::{Digest as _, Sha256};
use std::collections::BTreeMap;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::Mutex;

const DISTRIBUTION: &str = "22cee23aafb94c876e0949658fa38114f6d09650fe53572ceccbf0d0e191aeff";
const VERSION: &str = "Lean (version 4.30.0, arm64-apple-darwin24.6.0, commit d024af099ca4bf2c86f649261ebf59565dc8c622, Release)";

fn formal_directory() -> Result<PathBuf, Diagnostic> {
    #[cfg(feature = "installed-layout")]
    let dir = {
        let exe = std::env::current_exe()
            .and_then(fs::canonicalize)
            .map_err(io_error)?;
        let prefix = exe
            .parent()
            .and_then(Path::parent)
            .ok_or_else(|| error("W0002", "cannot locate the Makoto installation"))?;
        prefix.join("share/makoto/formal/saniwa")
    };
    #[cfg(not(feature = "installed-layout"))]
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../formal/saniwa");
    dir.canonicalize().map_err(|_| {
        error(
            "W0002",
            "cannot locate the toolchain's Saniwa verifier files",
        )
    })
}

macro_rules! module {
    ($path:literal) => {
        (
            $path,
            include_bytes!(concat!("../../../formal/lean/", $path)).as_slice(),
        )
    };
}
const MODULES: &[(&str, &[u8])] = &[
    module!("Makoto/Prelude.lean"),
    module!("Makoto/Proof/Termination.lean"),
    module!("Makoto/Proof/SeqSimp.lean"),
    module!("Makoto/Proof/WordSimp.lean"),
    module!("Makoto/Proof/Seq.lean"),
    module!("Makoto/Proof/Word.lean"),
    module!("Makoto/Proof/Auto.lean"),
];

#[derive(Clone, Debug)]
pub struct Toolchain {
    root: PathBuf,
    lib: PathBuf,
    support: PathBuf,
    producer: PathBuf,
    replay: PathBuf,
    frontend: PathBuf,
    exporter: PathBuf,
    lean: PathBuf,
    kernel: Digest,
    builder: Digest,
    base_receipts: PathBuf,
    support_files: Digest,
    producer_files: Digest,
}

impl Toolchain {
    /// Provision once per verifier process. No elan shims or package Lake files are run.
    pub fn locate() -> Result<Self, Diagnostics> {
        static LOCATED: Mutex<Option<Toolchain>> = Mutex::new(None);
        let mut cached = LOCATED
            .lock()
            .map_err(|_| diagnostics(error("W0002", "toolchain provisioning interrupted")))?;
        if let Some(tc) = cached.as_ref() {
            return Ok(tc.clone());
        }
        let tc = locate().map_err(diagnostics)?;
        *cached = Some(tc.clone());
        Ok(tc)
    }

    /// Inventory again the installation this toolchain runs, at the canonical root kept
    /// when it was located. [`Self::locate`] keeps its first measurement for the process
    /// and [`Self::kernel_digest`] returns that one. This measurement is never kept: it is
    /// what the installation holds now, so a caller can tell whether the files a run
    /// executed are still the ones that were authenticated before it.
    pub fn remeasure_kernel(&self) -> Result<Digest, Diagnostics> {
        kernel_inventory(&self.root).map_err(diagnostics)
    }

    pub(crate) fn base_builder_digest(&self) -> Digest {
        self.builder
    }
    pub(crate) fn receipt_directory(&self, bytes: u64) -> PathBuf {
        self.base_receipts
            .join(self.builder.to_hex())
            .join(bytes.to_string())
    }
    /// SHA-256 of the pinned distribution archive recorded by the formal toolchain.
    pub fn release_archive_sha256(&self) -> &'static str {
        include_str!("../../../formal/lean/lean-toolchain.sha256").trim_end()
    }
    pub fn kernel_digest(&self) -> Digest {
        self.kernel
    }
    pub fn prelude_digest(&self) -> Digest {
        digest(DigestKind::Prelude, MODULES[0].1)
    }
    pub(crate) fn support_digest(&self) -> Digest {
        digest(DigestKind::Source, MODULES[1].1)
    }
    pub fn lean(&self) -> &Path {
        &self.lean
    }
    pub fn replay(&self) -> &Path {
        &self.replay
    }
    pub fn frontend(&self) -> &Path {
        &self.frontend
    }
    pub fn exporter(&self) -> &Path {
        &self.exporter
    }
    pub fn kernel_lib(&self) -> &Path {
        &self.lib
    }
    pub fn proof_lib(&self) -> &Path {
        &self.producer
    }
    pub fn base_lib(&self) -> &Path {
        &self.support
    }
    // The pinned distribution and verifier installation are read-only to the producer.
    // Include every file, so an extra shadow module or private sidecar also fails.
    pub(crate) fn authenticate_support(&self) -> Result<(), Diagnostic> {
        if tree_digest(&self.support)? != self.support_files {
            return Err(error("W0003", "pinned support artifacts changed"));
        }
        Ok(())
    }
    pub(crate) fn authenticate_producer(&self) -> Result<(), Diagnostic> {
        if tree_digest(&self.producer)? != self.producer_files {
            return Err(error("W0003", "pinned proof library artifacts changed"));
        }
        Ok(())
    }
    pub(crate) fn root(&self) -> &Path {
        &self.root
    }
}

fn list_files(dir: &Path, root: &Path, files: &mut Vec<PathBuf>) -> Result<(), Diagnostic> {
    for entry in fs::read_dir(dir).map_err(io_error)? {
        let path = entry.map_err(io_error)?.path();
        let meta = fs::symlink_metadata(&path).map_err(io_error)?;
        if meta.is_dir() {
            list_files(&path, root, files)?;
        } else {
            if !path.canonicalize().map_err(io_error)?.starts_with(root) || !path.is_file() {
                return Err(error("W0011", "unexpected toolchain entry"));
            }
            files.push(path);
        }
    }
    Ok(())
}

fn inventory(root: &Path, dirs: &[&str]) -> Result<BTreeMap<String, String>, Diagnostic> {
    let mut paths = Vec::new();
    for dir in dirs {
        list_files(&root.join(dir), root, &mut paths)?;
    }
    let workers = std::thread::available_parallelism()
        .map(usize::from)
        .unwrap_or(1)
        .min(6)
        .min(paths.len())
        .max(1);
    std::thread::scope(|scope| {
        let mut tasks = Vec::new();
        for lane in 0..workers {
            let paths = &paths;
            tasks.push(
                scope.spawn(move || -> Result<Vec<(String, String)>, Diagnostic> {
                    let mut entries = Vec::new();
                    for path in paths.iter().skip(lane).step_by(workers) {
                        let name = path
                            .strip_prefix(root)
                            .ok()
                            .and_then(Path::to_str)
                            .ok_or_else(|| error("W0011", "invalid toolchain entry"))?;
                        let mut hash = Sha256::new();
                        io::copy(&mut fs::File::open(path).map_err(io_error)?, &mut hash)
                            .map_err(io_error)?;
                        entries.push((name.to_owned(), format!("{:x}", hash.finalize())));
                    }
                    Ok(entries)
                }),
            );
        }
        let mut sorted = BTreeMap::new();
        for task in tasks {
            sorted.extend(
                task.join()
                    .map_err(|_| error("W0002", "toolchain inventory interrupted"))??,
            );
        }
        Ok(sorted)
    })
}

fn tree_digest(dir: &Path) -> Result<Digest, Diagnostic> {
    let entries = inventory(dir, &[""])?;
    let preimage =
        to_canonical(&json!(entries)).map_err(|_| error("W0002", "invalid library inventory"))?;
    Ok(digest(DigestKind::Tool, preimage.as_bytes()))
}

// Lake may relink build/bin during another verifier's provisioning. Use immutable,
// content-named snapshots for the lifetime of this toolchain.
fn freeze_program(build: &Path, name: &str) -> Result<(PathBuf, Digest), Diagnostic> {
    let source = build.join("build/bin").join(name);
    let bytes = fs::read(&source).map_err(io_error)?;
    let id = digest(DigestKind::Tool, &bytes);
    let dest = build.join("executables").join(id.to_hex()).join(name);
    if dest.exists() {
        if fs::read(&dest).map_err(io_error)? != bytes {
            return Err(error("W0011", "compiled tool digest mismatch"));
        }
    } else {
        let parent = dest
            .parent()
            .ok_or_else(|| error("W0002", "missing tool directory"))?;
        fs::create_dir_all(parent).map_err(io_error)?;
        let stage = Scratch::new(parent)?;
        let tmp = stage.path().join("tool");
        fs::write(&tmp, bytes).map_err(io_error)?;
        fs::set_permissions(&tmp, fs::metadata(source).map_err(io_error)?.permissions())
            .map_err(io_error)?;
        fs::rename(tmp, &dest).map_err(io_error)?;
    }
    Ok((dest, id))
}

/// The identity of the Lean installation at `root`: every file of its program, header,
/// library and data directories, by relative path and content.
fn kernel_inventory(root: &Path) -> Result<Digest, Diagnostic> {
    let files = inventory(root, &["bin", "include", "lib", "share"])?;
    let preimage = to_canonical(&json!(files.into_iter().collect::<Vec<_>>()))
        .map_err(|_| error("W0002", "invalid toolchain inventory"))?;
    Ok(digest(DigestKind::Tool, preimage.as_bytes()))
}

fn locate() -> Result<Toolchain, Diagnostic> {
    let elan = std::env::var_os("ELAN_HOME")
        .map(PathBuf::from)
        .or_else(|| std::env::var_os("HOME").map(|s| PathBuf::from(s).join(".elan")))
        .ok_or_else(|| error("W0001", "pinned Lean 4.30.0 installation not found"))?;
    let root = elan
        .join("toolchains/leanprover--lean4---v4.30.0")
        .canonicalize()
        .map_err(|e| {
            if e.kind() == io::ErrorKind::NotFound {
                error("W0001", "pinned Lean 4.30.0 installation not found")
            } else {
                error("W0002", "could not inspect installed toolchain")
            }
        })?;
    // Authenticate executable code and the installed module artifacts (including private
    // parts) before running even --version. Record relative paths, never installation paths.
    let kernel = kernel_inventory(&root)?;
    if kernel.to_hex() != DISTRIBUTION {
        return Err(error(
            "W0011",
            "Lean distribution does not match the arm64 macOS 4.30.0 pin",
        ));
    }

    let lean = root.join("bin/lean");
    let formal = formal_directory()?;
    let mut version = command(&lean, &formal);
    version.arg("--version");
    let v = run(version, None)?;
    if !v.ok || !v.stderr.is_empty() || String::from_utf8_lossy(&v.stdout).trim_end() != VERSION {
        return Err(error("W0011", "unexpected Lean build identity"));
    }
    let build = formal.join(".lake");
    fs::create_dir_all(&build).map_err(io_error)?;
    let lock = fs::OpenOptions::new()
        .create(true)
        .truncate(false)
        .write(true)
        .open(build.join("saniwa-toolchain.lock"))
        .map_err(io_error)?;
    lock.lock().map_err(io_error)?;
    let mut lake = command(&root.join("bin/lake"), &formal);
    lake.env(
        "PATH",
        search_path(&[&root.join("bin"), Path::new("/usr/bin"), Path::new("/bin")])?,
    )
    .env("LEAN_SYSROOT", &root)
    .args([
        "--no-cache",
        "--rehash",
        "--wfail",
        "build",
        "saniwa-replay",
        "saniwa-export",
        "saniwa-frontend",
    ]);
    let result = run(lake, None)?;
    if !result.ok {
        let mut d = error("W0002", "tool-owned Saniwa Lake build failed");
        d.notes = lake_messages(&result);
        return Err(d);
    }
    let lib = root.join("lib/lean");
    let module_key = to_canonical(&json!(MODULES
        .iter()
        .map(|(p, b)| (p, digest(DigestKind::Source, b)))
        .collect::<Vec<_>>()))
    .map_err(|_| error("W0002", "invalid pinned library inventory"))?;
    let modules = build.join(format!(
        "library-v1-{}",
        digest(DigestKind::Tool, module_key.as_bytes()).to_hex()
    ));
    let receipts = build.join("library-receipts");
    fs::create_dir_all(&receipts).map_err(io_error)?;
    let library_receipt =
        |support_files: Digest, producer_files: Digest| -> Result<PathBuf, Diagnostic> {
            let record = to_canonical(&json!([kernel, module_key, support_files, producer_files]))
                .map_err(|_| error("W0002", "invalid library build receipt"))?;
            Ok(receipts.join(digest(DigestKind::Tool, record.as_bytes()).to_hex()))
        };
    if !modules.is_dir() {
        let stage = Scratch::new(&build)?;
        for (i, (rel, bytes)) in MODULES.iter().enumerate() {
            let path = stage.path().join("producer").join(rel);
            fs::create_dir_all(
                path.parent()
                    .ok_or_else(|| error("W0002", "invalid module path"))?,
            )
            .map_err(io_error)?;
            fs::write(&path, bytes).map_err(io_error)?;
            let output = Path::new(rel).with_extension("olean");
            let producer = stage.path().join("producer");
            let mut cmd = command(&lean, &producer);
            cmd.env("LEAN_PATH", search_path(&[&lib, &producer])?)
                .args(["-j1", "-Ddebug.skipKernelTC=false", "-o"])
                .arg(&output)
                .arg(rel);
            let out = run(cmd, None)?;
            if !out.ok || !out.stdout.is_empty() || !out.stderr.is_empty() {
                // `lean` was given the relative module path, so its messages name no host path.
                let mut d = error(
                    "W0002",
                    format!("pinned library generation failed for {rel}"),
                );
                d.notes = cli_messages(rel, &out);
                return Err(d);
            }
            if i < 2 {
                let dest = stage.path().join("base").join(&output);
                fs::create_dir_all(
                    dest.parent()
                        .ok_or_else(|| error("W0002", "invalid output path"))?,
                )
                .map_err(io_error)?;
                // These tool modules use the pre-module-system single-file olean format.
                fs::copy(producer.join(output), dest).map_err(io_error)?;
            }
        }
        let receipt = library_receipt(
            tree_digest(&stage.path().join("base"))?,
            tree_digest(&stage.path().join("producer"))?,
        )?;
        fs::write(receipt, []).map_err(io_error)?;
        fs::rename(stage.path(), &modules).map_err(io_error)?;
    }
    let support_files = tree_digest(&modules.join("base"))?;
    let producer_files = tree_digest(&modules.join("producer"))?;
    if !library_receipt(support_files, producer_files)?.is_file() {
        return Err(error(
            "W0011",
            "cached library differs from the verifier build receipt",
        ));
    }
    let (replay, replay_id) = freeze_program(&build, "saniwa-replay")?;
    let (frontend, frontend_id) = freeze_program(&build, "saniwa-frontend")?;
    let (exporter, _) = freeze_program(&build, "saniwa-export")?;
    let builder_record = to_canonical(&json!([
        replay_id,
        frontend_id,
        digest(DigestKind::Source, include_bytes!("base.rs")),
        digest(DigestKind::Source, include_bytes!("toolchain.rs"))
    ]))
    .map_err(|_| error("W0002", "invalid verifier build identity"))?;
    let builder = digest(DigestKind::Tool, builder_record.as_bytes());
    Ok(Toolchain {
        lean,
        root,
        lib,
        kernel,
        support_files,
        producer_files,
        support: modules.join("base"),
        producer: modules.join("producer"),
        replay,
        frontend,
        exporter,
        builder,
        base_receipts: build.join("base-receipts"),
    })
}

#[cfg(test)]
mod protocol_tests;
