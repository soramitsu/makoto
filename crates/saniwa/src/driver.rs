//! Public replay always validates the complete wire object and independently selects G<n>.
mod batch;
pub use batch::{check_many, produce_many, BATCH_SIZE};

use crate::evidence::MAX_EVIDENCE_BYTES;
use crate::process::{
    command, io_error, producer_watchdog, read_regular, run, Output, Scratch, WATCHDOG,
};
use crate::{error, Base, Evidence};
use makoto_base::Diagnostic;
use serde_json::{json, Value};
use std::{
    fs,
    path::Path,
    process::{Command, Stdio},
    time::Duration,
};

#[derive(Debug, PartialEq, Eq)]
pub enum Verdict {
    Accepted { axioms: Vec<String> },
    Rejected { reason: Diagnostic },
    Inconclusive { reason: Diagnostic },
}

impl Verdict {
    pub fn to_json(&self) -> Value {
        match self {
            Self::Accepted { axioms } => json!({"verdict":"accepted","axioms":axioms}),
            Self::Rejected { reason } => {
                json!({"verdict":"rejected","code":reason.code,"reason":reason.message})
            }
            Self::Inconclusive { reason } => {
                json!({"verdict":"inconclusive","code":reason.code,"reason":reason.message})
            }
        }
    }
}

pub(crate) fn worker_result(out: Output) -> Verdict {
    if !out.ok || !out.stderr.is_empty() {
        return incomplete();
    }
    parse_verdict(&out.stdout)
}

fn incomplete() -> Verdict {
    Verdict::Inconclusive {
        reason: error("W0008", "kernel worker did not return a complete verdict"),
    }
}

fn parse_verdict(bytes: &[u8]) -> Verdict {
    let Ok(Value::Object(object)) = serde_json::from_slice::<Value>(bytes) else {
        return incomplete();
    };
    if object.len() != 2 {
        return incomplete();
    }
    match object.get("verdict").and_then(Value::as_str) {
        Some("accepted") => {
            let Some(axs) = object.get("axioms").and_then(Value::as_array) else {
                return incomplete();
            };
            let mut axioms = Vec::new();
            for ax in axs {
                let Some(s @ ("propext" | "Quot.sound" | "Classical.choice")) = ax.as_str() else {
                    return incomplete();
                };
                if axioms.last().is_some_and(|a: &String| a.as_str() >= s) {
                    return incomplete();
                }
                axioms.push(s.to_owned());
            }
            Verdict::Accepted { axioms }
        }
        Some("rejected") => {
            object
                .get("reason")
                .and_then(Value::as_str)
                .map_or_else(incomplete, |msg| Verdict::Rejected {
                    reason: error("W0007", msg),
                })
        }
        Some("inconclusive") => {
            object
                .get("reason")
                .and_then(Value::as_str)
                .map_or_else(incomplete, |msg| Verdict::Inconclusive {
                    reason: error("W0008", msg),
                })
        }
        _ => incomplete(),
    }
}

pub fn check(base: &Base, goal_name: &str, evidence: &Evidence) -> Verdict {
    let (ordinal, goal) = match base.goal(goal_name) {
        Ok(g) => g,
        Err(reason) => return Verdict::Rejected { reason },
    };
    if let Err(reason) = evidence.bind(base.digest(), goal_name, goal) {
        return Verdict::Rejected { reason };
    }
    // An Evidence may have been constructed or mutated by a caller after decoding.
    match evidence.encode() {
        Ok(bytes) => replay(base, goal_name, ordinal, goal, &bytes),
        Err(reason) => Verdict::Rejected { reason },
    }
}

/// Strictly bind and check canonical hostile input without re-encoding its tables.
pub fn check_bytes(base: &Base, goal_name: &str, bytes: &[u8]) -> Verdict {
    let (ordinal, goal) = match base.goal(goal_name) {
        Ok(g) => g,
        Err(reason) => return Verdict::Rejected { reason },
    };
    if let Err(reason) = Evidence::decode_bound(bytes, base.digest(), goal_name, goal) {
        return Verdict::Rejected { reason };
    }
    replay(base, goal_name, ordinal, goal, bytes)
}

fn replay(
    base: &Base,
    goal_name: &str,
    ordinal: usize,
    goal: makoto_base::Digest,
    bytes: &[u8],
) -> Verdict {
    let launch = || -> Result<Verdict, Diagnostic> {
        let dir = Scratch::new(&std::env::temp_dir())?;
        let imports = dir.path().join("imports");
        base.snapshot(&imports)?;
        let input = dir.path().join("evidence");
        fs::write(&input, bytes).map_err(io_error)?;
        let tc = base.toolchain();
        let mut c = command(tc.replay(), dir.path());
        c.arg(tc.kernel_lib())
            .arg(tc.base_lib())
            .arg(imports)
            .arg(ordinal.to_string())
            .arg(base.digest().to_string())
            .arg(goal_name)
            .arg(goal.to_string())
            .stdin(Stdio::from(fs::File::open(input).map_err(io_error)?));
        Ok(worker_result(run(c, None)?))
    };
    launch().unwrap_or_else(|reason| {
        if reason.code == "W0003" {
            Verdict::Rejected { reason }
        } else {
            Verdict::Inconclusive {
                reason: error("W0008", reason.message),
            }
        }
    })
}

#[derive(Debug)]
pub struct ProduceError(Diagnostic);

impl ProduceError {
    /// A failed elaboration carries the pinned frontend's residue in the diagnostic notes.
    pub fn diagnostic(&self) -> &Diagnostic {
        &self.0
    }
}
impl From<Diagnostic> for ProduceError {
    fn from(e: Diagnostic) -> Self {
        Self(e)
    }
}

// Profile parameters are passed as separate argv elements. No path is interpolated into
// Seatbelt source. Everything not allowed here is denied: network, process creation (fork
// and posix_spawn), Mach and POSIX IPC, hard links, and writes outside SCRATCH. NOTES.md
// lists what the profile does not hide; tests/sandbox.rs checks both lists on a live host.
const PROFILE: &str = r#"(version 1)
(deny default)
; sandbox-exec execs the trusted producer program after applying this profile. Only that
; image may be executed, and process-fork stays denied, so the producer has no children.
(allow process-exec (literal (param "EXE")))
; dyld maps the program, the system libraries and the dyld shared cache.
(allow file-map-executable (literal (param "EXE")) (subpath (param "SYSROOT"))
  (subpath "/System/Library") (subpath "/usr/lib") (subpath "/private/var/db/dyld"))
; dyld, libSystem and Lean's path handling stat and realpath arbitrary paths. File
; metadata is therefore not hidden; contents are (next rule).
(allow file-read-metadata)
; Read-only contents: the program, the pinned Lean distribution (Init/Std/Lean .olean
; imports), the tool-owned proof library, the verifier's import snapshot, the scratch
; directory, the system libraries and three character devices.
(allow file-read* (literal (param "EXE")) (subpath (param "SYSROOT"))
  (subpath (param "PROOF")) (subpath (param "BASE")) (subpath (param "SCRATCH"))
  (subpath "/System/Library") (subpath "/usr/lib") (subpath "/private/var/db/dyld")
  (literal "/dev/null") (literal "/dev/urandom") (literal "/dev/random"))
; dyld on macOS 27 (observed on 27.2.1) opens the root directory itself while it locates
; the shared cache, before main. When that read is denied, dyld aborts every program,
; /usr/bin/true included, with SIGABRT. Only "/" itself is readable (its entry names),
; nothing below it.
(allow file-read-data (literal "/"))
(allow file-write* (subpath (param "SCRATCH")))
; Read-only kernel queries (CPU count, page size, OS version) made by libSystem and the
; Lean runtime. sysctl-write stays denied.
(allow sysctl-read)
"#;

// macOS refuses to apply a profile inside a process that is already sandboxed this way.
const SANDBOX_REFUSED: &[u8] = b"sandbox-exec: sandbox_apply: Operation not permitted\n";

fn sandbox(base: &Base, exe: &Path, scratch: &Path, imports: &Path) -> Result<Command, Diagnostic> {
    if !cfg!(target_os = "macos") {
        return Err(error(
            "W0005",
            "producer sandbox not supported in 0.1 on this host",
        ));
    }
    let tc = base.toolchain();
    let mut c = command(Path::new("/usr/bin/sandbox-exec"), scratch);
    for (key, path) in [
        ("EXE", exe),
        ("SYSROOT", tc.root()),
        ("PROOF", tc.proof_lib()),
        ("BASE", imports),
        ("SCRATCH", scratch),
    ] {
        let mut option = std::ffi::OsString::from(key);
        option.push("=");
        option.push(path);
        c.arg("-D").arg(option);
    }
    c.arg("-p").arg(PROFILE).arg(exe).env("TMPDIR", scratch);
    Ok(c)
}

/// Return the confined command for `exe` only after the same profile has started it once
/// without arguments. Each private producer program answers that with exactly its fixed
/// usage line and status 1 (see `main` in formal/saniwa/Frontend.lean and Exporter.lean),
/// before it reads anything. Any other outcome means the confined program cannot start on
/// this host: macOS refused the profile, the loader aborted under it, the launcher is
/// missing. Production then stops with W0005 (W0012 if the watchdog stopped the probe)
/// before any script text is elaborated.
fn confined(
    base: &Base,
    exe: &Path,
    scratch: &Path,
    imports: &Path,
    usage: &[u8],
) -> Result<Command, Diagnostic> {
    let unavailable = |message: &str| error("W0005", message);
    // The startup probe has a fixed 120 s limit independent of the configured producer
    // deadline and test hook. Its timeout is inconclusive before any script text exists.
    let probe = run(
        sandbox(base, exe, scratch, imports)?,
        Some(Duration::from_secs(120)),
    )
    .map_err(|e| {
        if e.code == WATCHDOG {
            e
        } else {
            unavailable("could not start sandboxed producer")
        }
    })?;
    if probe.stderr == SANDBOX_REFUSED {
        return Err(unavailable("macOS denied producer sandbox setup"));
    }
    if probe.code != Some(1) || !probe.stdout.is_empty() || probe.stderr != usage {
        return Err(unavailable(
            "producer program did not start under the sandbox profile",
        ));
    }
    sandbox(base, exe, scratch, imports)
}

fn producer_step(cmd: Command, frontend: bool) -> Result<(), Diagnostic> {
    // A producer stopped by the watchdog keeps its own code (W0012, inconclusive): it is
    // never reported like a failed tactic (W0006).
    let output = run(cmd, Some(producer_watchdog())).map_err(|e| {
        if e.code == "W0009" {
            error("W0005", "could not start sandboxed producer")
        } else {
            e
        }
    })?;
    if !output.ok || !output.stdout.is_empty() || !output.stderr.is_empty() {
        if output.stderr == SANDBOX_REFUSED {
            return Err(error("W0005", "macOS denied producer sandbox setup"));
        }
        return Err(producer_failure(&output.stderr, frontend));
    }
    Ok(())
}

fn producer_failure(stderr: &[u8], frontend: bool) -> Diagnostic {
    let mut diag = error(
        "W0006",
        "producer did not finish with a clean diagnostic log",
    );
    if frontend {
        // Only unsolved-goal residues from the frontend protocol are surfaced as
        // untrusted diagnostic notes. They never enter any digest or verifier decision.
        for line in String::from_utf8_lossy(stderr).lines() {
            if let Ok(v) = serde_json::from_str::<Value>(line) {
                if v["kind"] == "Tactic.unsolvedGoals" {
                    if let Some(state) = v["data"]
                        .as_str()
                        .filter(|s| s.starts_with("unsolved goals\n"))
                    {
                        diag.notes.push(state.to_owned());
                    }
                }
            }
        }
    } else if String::from_utf8_lossy(stderr).contains("not supported in 0.1") {
        diag.message = "proof requires a declaration not supported in 0.1".into();
    }
    diag
}

/// Evidence that `produce` returned, with the verdict of the replay it ran before returning.
#[derive(Debug)]
pub struct Produced {
    pub evidence: Evidence,
    /// The admitted axioms the final theorem depends on, exactly as `check` reported them
    /// when it accepted `evidence` against the requested goal and base: a fresh replay of
    /// `evidence.encode()`, the bytes a caller stores.
    pub axioms: Vec<String>,
}

/// Elaborate the A1 wrapper and export the term in separate sandboxed processes.
/// Return evidence only after it replays against the requested goal, together with that
/// replay's audited axiom set (a caller that stores these bytes need not replay them again
/// just to learn it; a release or a verifier replays what it bundles regardless).
pub fn produce(base: &Base, goal_name: &str, script: &str) -> Result<Produced, ProduceError> {
    let (ordinal, goal) = base.goal(goal_name)?;
    let tc = base.toolchain();
    tc.authenticate_producer()?;
    // The verifier-owned imports are a sibling outside the writable scratch subtree.
    let parent = Scratch::new(&std::env::temp_dir())?;
    let imports = parent.path().join("imports");
    base.snapshot(&imports)?;
    let scratch = Scratch::new(parent.path())?;
    let cwd = scratch.path();
    // Both programs must start under the profile before any script text is written or run,
    // so nothing a script does can turn its own failure into W0005.
    let mut elab = confined(
        base,
        tc.frontend(),
        cwd,
        &imports,
        b"invalid frontend arguments\n",
    )?;
    let mut exporter = confined(
        base,
        tc.exporter(),
        cwd,
        &imports,
        b"expected pinned library, Makoto library, base, wrapper, output, envelope, and goal number\n",
    )?;
    let wrapper = wrapper_text(ordinal, script);
    fs::write(cwd.join("Wrapper.lean"), wrapper).map_err(io_error)?;
    elab.arg(tc.kernel_lib())
        .arg(tc.proof_lib())
        .arg(&imports)
        .args(["Wrapper", "Wrapper.lean", "Wrapper.olean"]);
    producer_step(elab, true)?;
    let object = cwd.join("evidence.json");
    exporter
        .arg(tc.kernel_lib())
        .arg(tc.proof_lib())
        .arg(&imports)
        .arg(cwd.join("Wrapper.olean"))
        .arg(&object)
        .arg(base.digest().to_string())
        .arg(goal_name)
        .arg(goal.to_string())
        .arg(ordinal.to_string());
    producer_step(exporter, false)?;
    let evidence = Evidence::decode_bound(
        &read_regular(&object, MAX_EVIDENCE_BYTES)?,
        base.digest(),
        goal_name,
        goal,
    )?;
    match check(base, goal_name, &evidence) {
        Verdict::Accepted { axioms } => Ok(Produced { evidence, axioms }),
        Verdict::Rejected { reason } | Verdict::Inconclusive { reason } => Err(reason.into()),
    }
}

fn wrapper_text(ordinal: usize, script: &str) -> String {
    let mut wrapper = format!("import Makoto.Proof.Auto\nimport MakotoPkg.Defs\nimport MakotoPkg.Goals\ntheorem MakotoEvidence.ev : MakotoPkg.Goals.G{ordinal} := by\n  unfold MakotoPkg.Goals.G{ordinal}\n");
    for line in script.replace("\r\n", "\n").split('\n') {
        wrapper.push_str("  ");
        wrapper.push_str(line);
        wrapper.push('\n');
    }
    wrapper
}

#[cfg(test)]
mod protocol_tests;
