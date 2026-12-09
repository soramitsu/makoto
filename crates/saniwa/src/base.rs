//! Only a verifier's closed emitter may supply Lean to this module. A base manifest is
//! sealed in the local toolchain's receipt directory after compilation and declaration audit,
//! except by a live build, which issues no receipt and publishes no copy.
use crate::driver::worker_result;
use crate::process::{command, io_error, run, Scratch};
use crate::{diagnostics, error, Toolchain, Verdict};
use makoto_base::{
    digest, from_canonical, to_canonical, Diagnostic, Diagnostics, Digest, DigestKind,
};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use sha2::{Digest as _, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File};
use std::io::{self, BufReader, Read, Seek, Write};
use std::path::{Path, PathBuf};

/// Both inputs come from the same run of the trusted Ukehi emitter.
pub struct GeneratedGoals<'a> {
    pub text: &'a str,
    pub ids: &'a [String],
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Manifest {
    base: Digest,
    kernel: Digest,
    prelude: Digest,
    definitions: Digest,
    support: Vec<(String, Digest)>,
    goals: Vec<(String, Digest)>,
    artifacts: BTreeMap<String, SealedArtifact>,
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct SealedArtifact {
    bytes: u64,
    digest: Digest,
}

#[derive(Debug)]
pub struct Base {
    tc: Toolchain,
    dir: PathBuf,
    record: Manifest,
}

fn invalid(message: impl Into<String>) -> Diagnostic {
    error("W0003", message)
}
fn canonical(v: Value) -> Result<String, Diagnostic> {
    to_canonical(&v).map_err(|_| invalid("invalid base identity data"))
}
fn canonical_file(path: &Path) -> Result<Value, Diagnostic> {
    let (mut input, _) = regular_input(path)?;
    let mut text = String::new();
    input.read_to_string(&mut text).map_err(io_error)?;
    from_canonical(&text).map_err(|_| invalid("noncanonical verifier manifest"))
}

impl Base {
    /// Supply a verifier-owned workdir. Its goal-ids.json is Ukehi's freshly
    /// regenerated, canonical ordered array of IDs for this exact goals text.
    /// The returned verifier directory is fresh, including when concurrent builds share a workdir.
    pub fn build(workdir: &Path, defs_text: &str, goals_text: &str) -> Result<Self, Diagnostics> {
        let ids: Vec<String> = serde_json::from_value(
            canonical_file(&workdir.join("goal-ids.json")).map_err(diagnostics)?,
        )
        .map_err(|_| diagnostics(invalid("expected regenerated goal IDs in goal-ids.json")))?;
        Self::build_generated(
            workdir,
            defs_text,
            GeneratedGoals {
                text: goals_text,
                ids: &ids,
            },
        )
    }

    pub fn build_generated(
        workdir: &Path,
        defs_text: &str,
        goals: GeneratedGoals<'_>,
    ) -> Result<Self, Diagnostics> {
        let tc = Toolchain::locate()?;
        build(tc, workdir, defs_text, goals, Keep::Receipt).map_err(diagnostics)
    }

    /// Reuse an audited elaboration while editing proof scripts. Regenerate the
    /// ordered goal identity every time and authenticate every imported byte.
    /// Independent verification elaborates afresh (`build_generated`, or
    /// `build_generated_live` when it must leave nothing behind).
    pub fn build_generated_cached(
        workdir: &Path,
        defs_text: &str,
        goals: GeneratedGoals<'_>,
    ) -> Result<Self, Diagnostics> {
        let tc = Toolchain::locate()?;
        build(tc, workdir, defs_text, goals, Keep::Cache).map_err(diagnostics)
    }

    /// Elaborate afresh, as `build_generated` does, and leave nothing a later process
    /// could trust: no local receipt and no cached copy. Proofs are produced and checked
    /// from the returned value, which holds the manifest its imports are checked against.
    /// `Base::open` and `saniwa check` refuse its directory unless another build issued a
    /// receipt for the same manifest. For a caller that must leave no authority behind
    /// when it stops before it has finished with the base.
    pub fn build_generated_live(
        workdir: &Path,
        defs_text: &str,
        goals: GeneratedGoals<'_>,
    ) -> Result<Self, Diagnostics> {
        let tc = Toolchain::locate()?;
        build(tc, workdir, defs_text, goals, Keep::Nothing).map_err(diagnostics)
    }

    /// Open a frozen base directory. The caller keeps its input files stable while they
    /// are read. Only this toolchain's local, verifier-owned receipt can authorize oleans.
    /// The supplied base.json is streamed as a lookup key and is never deserialized.
    pub fn open(dir: &Path) -> Result<Self, Diagnostics> {
        let tc = Toolchain::locate()?;
        (|| {
            let (manifest, length) = regular_input(&dir.join("base.json"))?;
            let issued = tc.receipt_directory(length);
            // Only sizes of actual verifier-issued manifests are possible. This
            // also avoids hashing giant, unrecognized files just to reject them.
            if !issued.is_dir() {
                return Err(invalid("base has no local verifier receipt"));
            }
            let key = copy_and_hash(manifest, length, DigestKind::Tool, io::sink())?;
            let local = issued.join(key.to_hex());
            let (mut sealed, sealed_len) =
                regular_input(&local).map_err(|_| invalid("base has no local verifier receipt"))?;
            if sealed_len != length
                || copy_and_hash(&mut sealed, sealed_len, DigestKind::Tool, io::sink())? != key
            {
                return Err(invalid("invalid local verifier receipt"));
            }
            sealed.rewind().map_err(io_error)?;
            let record: Manifest = serde_json::from_reader(BufReader::new(sealed))
                .map_err(|_| invalid("invalid local verifier receipt"))?;
            if record.kernel != tc.kernel_digest()
                || record.prelude != tc.prelude_digest()
                || record.support != [("Makoto.Proof.Termination".into(), tc.support_digest())]
            {
                return Err(invalid("base and running toolchain differ"));
            }
            Ok(Self {
                tc,
                dir: dir.canonicalize().map_err(io_error)?,
                record,
            })
        })()
        .map_err(diagnostics)
    }

    /// Withdraw the local verifier receipt named by this base's manifest, whichever build
    /// issued it, and say whether one was held. Without it no later run opens a copy of
    /// these compiled modules, the cached one included; the base is elaborated again. For
    /// a caller that learns the kernel installation changed while this base was in use.
    pub fn revoke(&self) -> Result<bool, Diagnostics> {
        (|| match fs::remove_file(self.seal()?) {
            Ok(()) => Ok(true),
            Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(false),
            Err(e) => Err(io_error(e)),
        })()
        .map_err(diagnostics)
    }

    /// Where the local receipt of this base's manifest is, or would be.
    fn seal(&self) -> Result<PathBuf, Diagnostic> {
        let bytes = canonical(json!(self.record))?;
        Ok(self
            .tc
            .receipt_directory(bytes.len() as u64)
            .join(digest(DigestKind::Tool, bytes.as_bytes()).to_hex()))
    }

    pub fn directory(&self) -> &Path {
        &self.dir
    }
    pub fn digest(&self) -> Digest {
        self.record.base
    }
    pub fn definitions_digest(&self) -> Digest {
        self.record.definitions
    }
    pub fn toolchain(&self) -> &Toolchain {
        &self.tc
    }
    pub fn goals(&self) -> &[(String, Digest)] {
        &self.record.goals
    }
    pub fn goal_digest(&self, id: &str) -> Option<Digest> {
        self.goal(id).ok().map(|g| g.1)
    }
    pub(crate) fn goal(&self, id: &str) -> Result<(usize, Digest), Diagnostic> {
        self.record
            .goals
            .iter()
            .enumerate()
            .find(|(_, g)| g.0 == id)
            .map(|(i, g)| (i + 1, g.1))
            .ok_or_else(|| error("W0004", "unknown verifier-selected obligation"))
    }

    // Never import from a directory provided on the command line. Build a clean search
    // root from exactly the attested bytes; shadow modules, sidecars and symlinks stay out.
    pub(crate) fn snapshot(&self, dest: &Path) -> Result<(), Diagnostic> {
        self.tc.authenticate_support()?;
        fs::create_dir_all(dest.join("MakotoPkg")).map_err(io_error)?;
        for (name, expected) in &self.record.artifacts {
            let path = self.dir.join("MakotoPkg").join(name);
            let (source, length) = regular_input(&path)?;
            if length != expected.bytes {
                return Err(invalid("compiled module size mismatch"));
            }
            let output = File::create_new(dest.join("MakotoPkg").join(name)).map_err(io_error)?;
            let actual = copy_and_hash(source, expected.bytes, DigestKind::Artifact, output)?;
            if actual != expected.digest {
                return Err(invalid("compiled module digest mismatch"));
            }
        }
        Ok(())
    }
}

/// Read only regular files from a frozen input directory. Avoid opening devices,
/// directories, symlinks or FIFOs. Check the descriptor too before consuming it.
fn regular_input(path: &Path) -> Result<(File, u64), Diagnostic> {
    let input_error = |e: io::Error| {
        if e.kind() == io::ErrorKind::NotFound {
            invalid("missing verifier base file")
        } else {
            io_error(e)
        }
    };
    if !fs::symlink_metadata(path).map_err(input_error)?.is_file() {
        return Err(invalid("expected a regular verifier base file"));
    }
    let file = File::open(path).map_err(input_error)?;
    let meta = file.metadata().map_err(io_error)?;
    if !meta.is_file() {
        return Err(invalid("expected a regular verifier base file"));
    }
    Ok((file, meta.len()))
}

/// Hash the bytes streamed to the private snapshot. Stop if the observed length
/// changes. The prefix is the byte-exact makoto_base::digest framing; see the
/// DigestWriter request and the conformance test until base exposes a streaming API.
fn copy_and_hash(
    mut input: impl Read,
    mut remaining: u64,
    kind: DigestKind,
    mut dest: impl Write,
) -> Result<Digest, Diagnostic> {
    let mut h = Sha256::new();
    h.update(b"makoto.");
    h.update(kind.tag().as_bytes());
    h.update(b".v1\0");
    let mut buf = [0u8; 32768];
    loop {
        let n = match input.read(&mut buf) {
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            other => other.map_err(io_error)?,
        };
        if n == 0 {
            break;
        }
        remaining = remaining
            .checked_sub(n as u64)
            .ok_or_else(|| invalid("verifier base file grew while reading"))?;
        h.update(&buf[..n]);
        dest.write_all(&buf[..n]).map_err(io_error)?;
    }
    if remaining != 0 {
        return Err(invalid("verifier base file shrank while reading"));
    }
    Ok(Digest(h.finalize().into()))
}

// A cache hit gets the same private search root as a cold build. Only
// receipt-authenticated artifacts enter it, with sources supplied by Ukehi.
fn reuse(cache: &Path, workdir: &Path, expected: Digest, defs: &str, goals: &str) -> Option<Base> {
    let mut base = Base::open(cache).ok()?;
    if base.digest() != expected {
        return None;
    }
    let stage = Scratch::new(workdir).ok()?;
    base.snapshot(stage.path()).ok()?;
    let pkg = stage.path().join("MakotoPkg");
    fs::write(pkg.join("Defs.lean"), defs).ok()?;
    fs::write(pkg.join("Goals.lean"), goals).ok()?;
    fs::write(
        stage.path().join("base.json"),
        canonical(json!(base.record)).ok()?,
    )
    .ok()?;
    base.dir = stage.persist();
    Some(base)
}

// Publish complete directories atomically. A concurrent publisher can win
// the rename. Cache failures leave the freshly audited base usable.
fn publish(base: &Base, workdir: &Path, cache: &Path) -> Result<(), Diagnostic> {
    let stage = Scratch::new(workdir)?;
    base.snapshot(stage.path())?;
    fs::write(
        stage.path().join("base.json"),
        canonical(json!(base.record))?,
    )
    .map_err(io_error)?;
    fs::rename(stage.path(), cache).map_err(io_error)
}

/// What a successful build leaves for later processes besides the returned directory.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Keep {
    /// The local receipt, so that the returned directory can be opened from disk.
    Receipt,
    /// The receipt and a cached copy, which a later cached build reuses.
    Cache,
    /// Neither. The returned directory opens only under a receipt that another build
    /// issued for the same manifest.
    Nothing,
}

fn build(
    tc: Toolchain,
    workdir: &Path,
    defs: &str,
    goals: GeneratedGoals<'_>,
    keep: Keep,
) -> Result<Base, Diagnostic> {
    tc.authenticate_support()?;
    let expected_defs = definitions_inventory(defs)?;
    let statements = goal_statements(goals.text)?;
    if goals.ids.len() != statements.len()
        || goals.ids.iter().collect::<BTreeSet<_>>().len() != statements.len()
        || goals.ids.iter().any(|id| !crate::scripts::valid_id(id))
    {
        return Err(invalid(
            "expected one distinct regenerated obligation ID per goal",
        ));
    }
    let definitions = digest(DigestKind::Definitions, defs.as_bytes());
    let prelude = tc.prelude_digest();
    let ordered = goals.ids.iter().zip(statements).map(|(id,statement)| {
        let data = canonical(json!({"rules":1,"prelude":prelude,"definitions":definitions,"statement":statement}))?;
        Ok((id.clone(),digest(DigestKind::Goal,data.as_bytes())))
    }).collect::<Result<Vec<_>,Diagnostic>>()?;
    let support = vec![("Makoto.Proof.Termination".to_owned(), tc.support_digest())];
    let kernel = tc.kernel_digest();
    let data = canonical(
        json!({"kernel":kernel,"prelude":prelude,"definitions":definitions,"support":support,"goals":ordered}),
    )?;
    let base = digest(DigestKind::Base, data.as_bytes());
    fs::create_dir_all(workdir).map_err(io_error)?;
    let cache = workdir.join(format!(
        "audited-{}-{}",
        tc.base_builder_digest().to_hex(),
        base.to_hex()
    ));
    if keep == Keep::Cache && cache.is_dir() {
        if let Some(hit) = reuse(&cache, workdir, base, defs, goals.text) {
            return Ok(hit);
        }
    }
    let stage = Scratch::new(workdir)?;
    let dir = stage.path();
    let pkg = dir.join("MakotoPkg");
    fs::create_dir(&pkg).map_err(io_error)?;
    for (module, src) in [("Defs", defs), ("Goals", goals.text)] {
        let source = format!("MakotoPkg/{module}.lean");
        fs::write(dir.join(&source), src).map_err(io_error)?;
        let mut c = command(tc.frontend(), dir);
        c.arg(tc.kernel_lib())
            .arg(tc.base_lib())
            .arg(dir)
            .arg(format!("MakotoPkg.{module}"))
            .arg(&source)
            .arg(format!("MakotoPkg/{module}.olean"));
        let output = run(c, None)?;
        if !output.ok || !output.stdout.is_empty() || !output.stderr.is_empty() {
            // lean always receives a relative source path; never leak host paths from a system error.
            // The frontend's messages become notes, positioned in the generated module and in
            // terms of generated names; mapping those to source items is the caller's (it
            // has Ukehi's name map). They are diagnostic text only.
            let mut d = invalid(format!(
                "generated MakotoPkg.{module} did not elaborate with a clean diagnostic log"
            ));
            d.notes = crate::process::frontend_messages(&source, &output.stderr);
            return Err(d);
        }
    }
    let expected_file = dir.join("expected.json");
    fs::write(&expected_file, canonical(json!(expected_defs))?).map_err(io_error)?;
    let mut audit = command(tc.replay(), dir);
    audit
        .arg("audit-base")
        .arg(tc.kernel_lib())
        .arg(tc.base_lib())
        .arg(dir)
        .arg(ordered.len().to_string())
        .arg(&expected_file);
    match worker_result(run(audit, None)?) {
        Verdict::Accepted { .. } => (),
        Verdict::Rejected { reason } | Verdict::Inconclusive { reason } => {
            return Err(invalid(reason.message))
        }
    }
    let mut artifacts = BTreeMap::new();
    for module in ["Defs", "Goals"] {
        for suffix in ["olean", "olean.private", "olean.server", "ir"] {
            let name = format!("{module}.{suffix}");
            let path = pkg.join(&name);
            if suffix == "olean" || path.exists() {
                let (input, bytes) = regular_input(&path)?;
                let digest = copy_and_hash(input, bytes, DigestKind::Artifact, io::sink())?;
                artifacts.insert(name, SealedArtifact { bytes, digest });
            }
        }
    }
    let record = Manifest {
        base,
        goals: ordered,
        artifacts,
        kernel,
        support,
        prelude,
        definitions,
    };
    let bytes = canonical(json!(record))?;
    fs::write(dir.join("base.json"), &bytes).map_err(io_error)?;
    if keep != Keep::Nothing {
        let receipts = tc.receipt_directory(bytes.len() as u64);
        fs::create_dir_all(&receipts).map_err(io_error)?;
        let seal = receipts.join(digest(DigestKind::Tool, bytes.as_bytes()).to_hex());
        // Publish a private verifier copy atomically, even for concurrent identical
        // compilations. Its inode must not be shared with a caller-writable base.
        let pending = Scratch::new(&receipts)?;
        let private = pending.path().join("record");
        fs::write(&private, bytes).map_err(io_error)?;
        fs::rename(private, seal).map_err(io_error)?;
    }
    let built = Base {
        tc,
        dir: stage.persist(),
        record,
    };
    if keep == Keep::Cache {
        let _ = publish(&built, workdir, &cache);
    }
    Ok(built)
}

// These readers describe Ukehi's fixed module layout, not a parser for user-supplied Lean.
const DEFS_HEADER: &str = "import Makoto.Prelude\nimport Makoto.Proof.Termination\n\nnamespace MakotoPkg\nnoncomputable section\n";
const GOALS_HEADER: &str = "import MakotoPkg.Defs\n\nnamespace MakotoPkg.Goals\n";

fn blocks<'a>(text: &'a str, header: &str, footer: &str) -> Result<Vec<&'a str>, Diagnostic> {
    let inside = text
        .strip_prefix(header)
        .and_then(|s| s.strip_suffix(footer))
        .ok_or_else(|| invalid("unexpected generated module prologue or footer"))?;
    if inside == "\n" {
        return Ok(Vec::new());
    }
    let inside = inside
        .strip_prefix('\n')
        .and_then(|s| s.strip_suffix("\n\n"))
        .ok_or_else(|| invalid("unexpected spacing around generated declarations"))?;
    if inside
        .lines()
        .any(|s| s.ends_with(' ') || s.contains(['\r', '\t']))
    {
        return Err(invalid("unexpected whitespace in generated declarations"));
    }
    Ok(inside.split("\n\n").collect())
}

fn source_ident(s: &str) -> bool {
    let mut bytes = s.bytes();
    bytes
        .next()
        .is_some_and(|c| c.is_ascii_alphabetic() || c == b'_')
        && bytes.all(|c| c.is_ascii_alphanumeric() || c == b'_')
}

fn definitions_inventory(text: &str) -> Result<Vec<(String, String)>, Diagnostic> {
    let mut names = Vec::new();
    for block in blocks(text, DEFS_HEADER, "end\nend MakotoPkg\n")? {
        let mut lines = block.lines();
        let (command, rest) = lines
            .next()
            .and_then(|l| l.split_once(' '))
            .ok_or_else(|| invalid("missing generated declaration"))?;
        let (kind, prefix) = match command {
            "def" => ("def", "sf_"),
            "structure" | "inductive" => ("induct", "T_"),
            _ => {
                return Err(invalid(
                    "command not supported in 0.1 generated definitions",
                ))
            }
        };
        let name = rest.split([' ', ':', '(']).next().unwrap_or("");
        let Some((module, item)) = name.split_once('.') else {
            return Err(invalid("invalid generated name"));
        };
        if !module.strip_prefix("m_").is_some_and(source_ident)
            || !item.strip_prefix(prefix).is_some_and(source_ident)
        {
            return Err(invalid("invalid generated declaration name"));
        }
        for line in lines {
            if line.starts_with("  ")
                || (kind == "induct"
                    && (line == "deriving DecidableEq"
                        || line.starts_with("instance : Inhabited ")))
                || (kind == "def"
                    && (line.starts_with("termination_by ")
                        || line == "decreasing_by makoto_decreasing"))
            {
                continue;
            }
            return Err(invalid("unexpected generated declaration body"));
        }
        names.push((format!("MakotoPkg.{name}"), kind.to_owned()));
    }
    Ok(names)
}

fn goal_statements(text: &str) -> Result<Vec<String>, Diagnostic> {
    let mut statements = Vec::new();
    for block in blocks(text, GOALS_HEADER, "end MakotoPkg.Goals\n")? {
        let mut lines = block.lines();
        let header = format!("def G{} : Prop :=", statements.len() + 1);
        if lines.next() != Some(header.as_str()) {
            return Err(invalid(
                "goal definitions must be consecutive starting at G1",
            ));
        }
        let rhs = lines
            .map(|line| {
                line.strip_prefix("  ")
                    .filter(|s| !s.is_empty())
                    .ok_or_else(|| invalid("invalid generated goal body"))
            })
            .collect::<Result<Vec<_>, _>>()?;
        if rhs.is_empty() {
            return Err(invalid("missing generated goal statement"));
        }
        statements.push(rhs.join("\n"));
    }
    Ok(statements)
}

#[cfg(test)]
mod live_tests {
    use super::*;
    use crate::evidence::Evidence;
    #[cfg(unix)]
    use std::os::unix::fs::MetadataExt;
    #[cfg(windows)]
    use std::os::windows::fs::OpenOptionsExt;

    const DEFS: &str = "import Makoto.Prelude\nimport Makoto.Proof.Termination\n\nnamespace MakotoPkg\nnoncomputable section\n\nend\nend MakotoPkg\n";
    const GOALS: &str = "import MakotoPkg.Defs\n\nnamespace MakotoPkg.Goals\n\ndef G1 : Prop :=\n  True\n\nend MakotoPkg.Goals\n";

    const LIVE: &str = "base::live_tests::a_live_base_leaves_no_receipt_and_takes_no_cached_copy";

    /// The qualification below is ignored by default and fails when it is asked to run
    /// without the pinned Lean (D-83). Lean is hidden by an empty `ELAN_HOME`.
    #[test]
    fn the_live_base_qualification_never_passes_without_lean() {
        let empty = Scratch::new(&std::env::temp_dir()).unwrap();
        let run = |args: &[&str]| {
            let out = std::process::Command::new(std::env::current_exe().unwrap())
                .args(args)
                .env("ELAN_HOME", empty.path())
                .env_remove("RUST_TEST_NOCAPTURE")
                .output()
                .unwrap();
            let text = [out.stdout, out.stderr].concat();
            (out.status.success(), String::from_utf8_lossy(&text).into_owned())
        };
        let (listed, tests) = run(&["--list", "--ignored"]);
        assert!(listed && tests.lines().any(|line| line == format!("{LIVE}: test")), "{tests}");
        let (passed, output) = run(&["--exact", LIVE]);
        assert!(passed && output.contains("0 passed; 0 failed; 1 ignored"), "{output}");
        let (passed, output) = run(&["--ignored", "--exact", LIVE]);
        assert!(!passed, "the qualification passed without Lean:\n{output}");
        assert!(
            output.contains("this Lean qualification was asked to run, but")
                && output.contains("0 passed; 1 failed"),
            "{output}"
        );
    }

    /// A live base checks proofs from the value it returns and leaves no receipt and no
    /// cached copy, so its directory cannot be opened. It elaborates afresh beside a warm
    /// cache and leaves the cached copy's receipt as it was. The goal ID is unique to this
    /// run of the test, so no earlier build issued a receipt for this manifest.
    #[test]
    #[ignore = "requires the pinned Lean 4.30.0 installation; run with `-- --ignored`"]
    fn a_live_base_leaves_no_receipt_and_takes_no_cached_copy() {
        if let Err(ds) = Toolchain::locate() {
            panic!("this Lean qualification was asked to run, but the pinned Lean 4.30.0 is not usable: {ds:?}");
        }
        let now = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let ids = [format!(
            "main::live_{}_{now}#s0.assert.1",
            std::process::id()
        )];
        let goals = || GeneratedGoals {
            text: GOALS,
            ids: &ids,
        };
        let work = Scratch::new(&std::env::temp_dir()).unwrap();
        let copies = || {
            fs::read_dir(work.path())
                .unwrap()
                .map(|entry| entry.unwrap().path())
                .filter(|p| p.file_name().unwrap().to_string_lossy().starts_with("audited-"))
                .collect::<Vec<_>>()
        };

        let live = Base::build_generated_live(work.path(), DEFS, goals()).unwrap();
        let seal = live.seal().unwrap();
        assert!(!seal.exists(), "a live build issued {seal:?}");
        assert_eq!(copies(), Vec::<PathBuf>::new(), "a live build published a copy");
        let refused = Base::open(live.directory()).unwrap_err().into_vec();
        assert_eq!(
            (refused[0].code.as_str(), refused[0].message.as_str()),
            ("W0003", "base has no local verifier receipt")
        );
        let mut ev = Evidence::decode(include_bytes!("../tests/wire/true-intro.json")).unwrap();
        ev.base = live.digest();
        ev.goal.id = ids[0].as_str().into();
        ev.goal.digest = live.goals()[0].1;
        let verdict = crate::check(&live, &ids[0], &ev);
        assert!(matches!(verdict, crate::Verdict::Accepted { .. }), "{verdict:?}");
        assert!(!seal.exists());
        assert!(!live.revoke().unwrap(), "no receipt was held");

        // A warm cache: the copy is published and opens under its receipt.
        let cached = Base::build_generated_cached(work.path(), DEFS, goals()).unwrap();
        assert_eq!(cached.digest(), live.digest());
        let [copy] = copies().try_into().expect("one published copy");
        assert_eq!(Base::open(&copy).unwrap().digest(), live.digest());
        #[cfg(unix)]
        let issued = fs::metadata(&seal).unwrap().ino();
        // Deny write and delete sharing while the live build consults the existing receipt.
        #[cfg(windows)]
        let issued = fs::File::options().read(true).share_mode(1).open(&seal).unwrap();
        let again = Base::build_generated_live(work.path(), DEFS, goals()).unwrap();
        // A reused copy has no `expected.json`; a fresh elaboration writes one.
        assert!(again.directory().join("expected.json").is_file());
        #[cfg(unix)]
        assert_eq!(fs::metadata(&seal).unwrap().ino(), issued);
        #[cfg(windows)]
        drop(issued);
        assert!(again.revoke().unwrap(), "the cached copy's receipt was held");
        assert!(!seal.exists());
        assert!(Base::open(&copy).is_err());
    }
}

#[cfg(test)]
mod streaming_tests {
    use super::*;

    #[test]
    fn base_files_must_be_regular() {
        let scratch = Scratch::new(&std::env::temp_dir()).unwrap();
        let path = scratch.path().join("frozen");
        assert_eq!(regular_input(&path).unwrap_err().code, "W0003");
        assert_eq!(regular_input(scratch.path()).unwrap_err().code, "W0003");
        fs::write(&path, b"bytes").unwrap();
        assert_eq!(regular_input(&path).unwrap().1, 5);
        #[cfg(unix)]
        {
            let link = scratch.path().join("indirect");
            std::os::unix::fs::symlink(path, &link).unwrap();
            assert_eq!(regular_input(&link).unwrap_err().code, "W0003");
        }
    }

    #[test]
    fn artifact_and_receipt_streams_match_shared_digest_framing() {
        let input = (0..100_000).map(|i| (i % 197) as u8).collect::<Vec<_>>();
        for kind in [DigestKind::Tool, DigestKind::Artifact] {
            let mut copy = Vec::new();
            let hash =
                copy_and_hash(input.as_slice(), input.len() as u64, kind, &mut copy).unwrap();
            assert_eq!(hash, digest(kind, &input));
            assert_eq!(copy, input);
            let empty = copy_and_hash(&[][..], 0, kind, io::sink()).unwrap();
            assert_eq!(empty, digest(kind, b""));
        }
        for size in [input.len() as u64 - 1, input.len() as u64 + 1] {
            let mut sink = Vec::new();
            assert_eq!(
                copy_and_hash(input.as_slice(), size, DigestKind::Artifact, &mut sink)
                    .unwrap_err()
                    .code,
                "W0003"
            );
            assert!(sink.len() <= size as usize);
        }
    }
}

#[cfg(test)]
mod protocol_tests;

#[cfg(all(test, unix))]
pub(crate) mod worker_tests;
