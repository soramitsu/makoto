//! Fixed child environments and verifier-owned temporary files.
use crate::error;
use makoto_base::Diagnostic;
use std::ffi::OsString;
use std::fs::{self, DirBuilder, File};
use std::io::{self, Read};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

#[cfg(unix)]
use std::os::unix::fs::DirBuilderExt;

pub(crate) fn io_error(_: io::Error) -> Diagnostic {
    error(
        "W0009",
        "could not access a required verifier file or process",
    )
}

pub(crate) fn search_path(dirs: &[&Path]) -> Result<OsString, Diagnostic> {
    std::env::join_paths(dirs).map_err(|_| error("W0009", "invalid module directory"))
}

pub(crate) fn command(program: &Path, cwd: &Path) -> Command {
    let mut c = Command::new(program);
    c.current_dir(cwd)
        .env_clear()
        .env("LC_ALL", "C")
        .env("TZ", "UTC")
        .stdin(Stdio::null());
    c
}

pub(crate) struct Scratch(PathBuf);

impl Scratch {
    pub(crate) fn new(parent: &Path) -> Result<Self, Diagnostic> {
        static SERIAL: AtomicU64 = AtomicU64::new(0);
        let parent = parent.canonicalize().map_err(io_error)?;
        loop {
            let n = SERIAL.fetch_add(1, Ordering::Relaxed);
            let path = parent.join(format!(".saniwa-{}-{n}", std::process::id()));
            let builder = &mut DirBuilder::new();
            #[cfg(unix)]
            builder.mode(0o700);
            match builder.create(&path) {
                Ok(()) => return Ok(Self(path)),
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(io_error(e)),
            }
        }
    }

    pub(crate) fn path(&self) -> &Path {
        &self.0
    }

    pub(crate) fn persist(mut self) -> PathBuf {
        std::mem::take(&mut self.0)
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        if !self.0.as_os_str().is_empty() {
            let _ = fs::remove_dir_all(&self.0);
        }
    }
}

/// Refuse a replaced leaf at open time and inspect the actual descriptor before
/// consuming anything. On Unix a swapped FIFO must not block waiting for a writer.
pub(crate) fn open_regular(path: &Path) -> io::Result<(File, fs::Metadata)> {
    #[cfg(unix)]
    let file = {
        use rustix::fs::{open, Mode, OFlags};
        let flags =
            OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::NOCTTY | OFlags::CLOEXEC;
        File::from(open(path, flags, Mode::empty())?)
    };
    #[cfg(windows)]
    let file = makoto_base::windows_fs::regular(path)?;
    #[cfg(not(any(unix, windows)))]
    let file = File::open(path)?;
    let metadata = file.metadata()?;
    if !metadata.is_file() {
        return Err(io::Error::other("expected a regular file"));
    }
    Ok((file, metadata))
}

/// Check the size before reading, then enforce it while reading too. A producer's scratch
/// is opened only after its process has exited. The Seatbelt profile denies subprocesses.
pub(crate) fn read_regular(path: &Path, limit: usize) -> Result<Vec<u8>, Diagnostic> {
    let meta = fs::symlink_metadata(path).map_err(io_error)?;
    if !meta.is_file() {
        return Err(error("W0009", "expected a regular file"));
    }
    if meta.len() > limit as u64 {
        return Err(error("W0101", "file exceeds the byte limit"));
    }
    let (file, opened) = open_regular(path).map_err(io_error)?;
    if opened.len() != meta.len() {
        return Err(error("W0009", "file length changed before reading"));
    }
    read_sized(file, opened.len(), limit)
}

pub(crate) fn read_sized(file: File, length: u64, limit: usize) -> Result<Vec<u8>, Diagnostic> {
    if length > limit as u64 {
        return Err(error("W0101", "file exceeds the byte limit"));
    }
    // One extra byte detects growth without reserving the whole policy limit.
    let bound = usize::try_from(length)
        .ok()
        .and_then(|n| n.checked_add(1))
        .ok_or_else(|| error("W0101", "file too large to read"))?;
    let mut bytes = Vec::new();
    bytes
        .try_reserve_exact(bound)
        .map_err(|_| error("W0101", "file too large to read"))?;
    file.take(bound as u64)
        .read_to_end(&mut bytes)
        .map_err(io_error)?;
    if bytes.len() > limit {
        return Err(error("W0101", "file exceeds the byte limit"));
    }
    if bytes.len() as u64 != length {
        return Err(error("W0009", "file length changed while reading"));
    }
    Ok(bytes)
}

// Drain both pipes concurrently even after hitting the retention limit. This keeps a noisy
// elaborator from deadlocking, or allocating an unbounded diagnostic in the Rust process.
fn drain(mut pipe: impl Read) -> io::Result<Vec<u8>> {
    const KEEP: usize = 64 * 1024;
    let mut out = Vec::new();
    let mut chunk = [0u8; 8192];
    loop {
        let n = pipe.read(&mut chunk)?;
        if n == 0 {
            return Ok(out);
        }
        out.extend_from_slice(&chunk[..n.min(KEEP - out.len())]);
    }
}

/// Bounds on the Lean messages a diagnostic carries as notes: at most `NOTE_COUNT` messages
/// of at most `NOTE_BYTES` bytes each (both pipes are already cut at 64 KiB while draining).
pub(crate) const NOTE_COUNT: usize = 12;
pub(crate) const NOTE_BYTES: usize = 4096;

/// Bound a list of messages for use as diagnostic notes. The text is diagnostic only: it
/// never enters a digest or a decision.
pub(crate) fn bounded_notes(messages: Vec<String>) -> Vec<String> {
    let total = messages.len();
    let mut notes: Vec<String> = messages
        .into_iter()
        .take(NOTE_COUNT)
        .map(|m| {
            if m.len() <= NOTE_BYTES {
                return m;
            }
            let mut end = NOTE_BYTES;
            while !m.is_char_boundary(end) {
                end -= 1;
            }
            format!(
                "{} … [truncated: first {end} of {} bytes]",
                &m[..end],
                m.len()
            )
        })
        .collect();
    if total > NOTE_COUNT {
        notes.push(format!("{} further messages not shown", total - NOTE_COUNT));
    }
    notes
}

/// The messages the tool-owned frontend reports for a trusted module (one JSON object per
/// line on its standard error, see `requireClean` in formal/saniwa/Frontend.lean), as
/// `<source>:<line>:<column>: <severity>: <text>`. `source` is the relative name the frontend
/// was given, so no host path appears. Without any such object, the frontend's own lines.
pub(crate) fn frontend_messages(source: &str, stderr: &[u8]) -> Vec<String> {
    let text = String::from_utf8_lossy(stderr);
    let mut messages = Vec::new();
    for line in text.lines() {
        let Ok(serde_json::Value::Object(v)) = serde_json::from_str::<serde_json::Value>(line)
        else {
            continue;
        };
        if v.get("kind").and_then(serde_json::Value::as_str) != Some("message") {
            continue;
        }
        let field = |k: &str| v.get(k).and_then(serde_json::Value::as_str);
        let number = |k: &str| v.get(k).and_then(serde_json::Value::as_u64);
        if let (Some(severity), Some(l), Some(c), Some(data)) = (
            field("severity"),
            number("line"),
            number("column"),
            field("data"),
        ) {
            messages.push(format!("{source}:{l}:{c}: {severity}: {data}"));
        }
    }
    if messages.is_empty() {
        messages.extend(
            text.lines()
                .filter(|l| !l.trim().is_empty())
                .map(str::to_owned),
        );
    }
    bounded_notes(messages)
}

/// The messages of the `lean` command line compiling `source` (relative to its working
/// directory): each starts with a `<source>:<line>:<column>:` line; continuation lines stay
/// with their message.
pub(crate) fn cli_messages(source: &str, out: &Output) -> Vec<String> {
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let starts = |line: &str| {
        line.strip_prefix(source)
            .and_then(|r| r.strip_prefix(':'))
            .is_some_and(|r| r.starts_with(|c: char| c.is_ascii_digit()))
    };
    let mut messages: Vec<String> = Vec::new();
    for line in text.lines() {
        match messages.last_mut() {
            Some(m) if !starts(line) => {
                m.push('\n');
                m.push_str(line);
            }
            _ if line.trim().is_empty() => {}
            _ => messages.push(line.to_owned()),
        }
    }
    for m in &mut messages {
        m.truncate(m.trim_end().len());
    }
    bounded_notes(messages)
}

/// The error and warning lines of a failed Lake build (its log), or its last lines when it
/// printed none.
pub(crate) fn lake_messages(out: &Output) -> Vec<String> {
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let lines: Vec<&str> = text.lines().filter(|l| !l.trim().is_empty()).collect();
    let flagged: Vec<String> = lines
        .iter()
        .filter(|l| l.starts_with("error:") || l.starts_with("warning:"))
        .map(|l| (*l).to_owned())
        .collect();
    if flagged.is_empty() {
        let tail = lines.len().saturating_sub(NOTE_COUNT);
        bounded_notes(lines[tail..].iter().map(|l| (*l).to_owned()).collect())
    } else {
        bounded_notes(flagged)
    }
}

pub(crate) struct Output {
    pub ok: bool,
    /// None when a signal ended the process.
    pub code: Option<i32>,
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
}

/// The code of a process stopped by the host watchdog. The outcome is inconclusive (ch. 04
/// §4 item 6, §7 item 1): it says nothing about the goal, and is never a failed proof.
pub(crate) const WATCHDOG: &str = "W0012";

/// Wall time for each producer step. This host setting does not enter proof
/// identity or replay. Sandbox startup probes retain their own fixed limit.
pub(crate) fn producer_watchdog() -> Duration {
    watchdog_limit(
        std::env::var("SANIWA_PRODUCER_SECONDS").ok().as_deref(),
        std::env::var("SANIWA_TEST_WATCHDOG_MS").ok().as_deref(),
    )
}

fn watchdog_limit(seconds: Option<&str>, test_ms: Option<&str>) -> Duration {
    let seconds = seconds
        .and_then(|v| v.parse::<u64>().ok())
        .filter(|n| (1..=1800).contains(n))
        .unwrap_or(120);
    let limit = Duration::from_secs(seconds);
    test_ms
        .and_then(|v| v.parse::<u64>().ok())
        .map(Duration::from_millis)
        .map_or(limit, |d| d.min(limit))
}

pub(crate) fn run(cmd: Command, timeout: Option<Duration>) -> Result<Output, Diagnostic> {
    run_with_progress(cmd, timeout, || false)
}

/// Only the fixed-script batch worker can renew the watchdog. Its caller
/// counts transitions to distinct, preselected jobs, including failed ones.
pub(crate) fn run_with_progress(
    mut cmd: Command,
    timeout: Option<Duration>,
    mut advanced: impl FnMut() -> bool,
) -> Result<Output, Diagnostic> {
    let mut child = cmd
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(io_error)?;
    let stdout = child
        .stdout
        .take()
        .ok_or_else(|| error("W0009", "missing output pipe"))?;
    let stderr = child
        .stderr
        .take()
        .ok_or_else(|| error("W0009", "missing diagnostic pipe"))?;
    std::thread::scope(|scope| {
        let out = scope.spawn(move || drain(stdout));
        let err = scope.spawn(move || drain(stderr));
        let mut start = Instant::now();
        let status = if let Some(limit) = timeout {
            loop {
                if let Some(status) = child.try_wait().map_err(io_error)? {
                    break status;
                }
                if advanced() {
                    start = Instant::now();
                }
                if start.elapsed() >= limit {
                    let _ = child.kill();
                    child.wait().map_err(io_error)?;
                    let after = if limit.subsec_millis() == 0 {
                        format!("{} s", limit.as_secs())
                    } else {
                        format!("{} ms", limit.as_millis())
                    };
                    return Err(error(
                        WATCHDOG,
                        format!(
                            "the host watchdog stopped the producer after {after} of host time (inconclusive)"
                        ),
                    ));
                }
                std::thread::sleep(Duration::from_millis(20));
            }
        } else {
            child.wait().map_err(io_error)?
        };
        let stdout = out
            .join()
            .map_err(|_| error("W0009", "output read failed"))?
            .map_err(io_error)?;
        let stderr = err
            .join()
            .map_err(|_| error("W0009", "diagnostic read failed"))?
            .map_err(io_error)?;
        Ok(Output {
            ok: status.success(),
            code: status.code(),
            stdout,
            stderr,
        })
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn regular_reads_check_exact_size_and_detect_drift() {
        let dir = Scratch::new(&std::env::temp_dir()).unwrap();
        let path = dir.path().join("proof");
        fs::write(&path, []).unwrap();
        assert!(read_regular(&path, 0).unwrap().is_empty());
        fs::write(&path, b"abc").unwrap();
        assert_eq!(read_regular(&path, 3).unwrap(), b"abc");
        assert_eq!(read_regular(&path, usize::MAX).unwrap(), b"abc");
        assert_eq!(read_regular(&path, 2).unwrap_err().code, "W0101");
        assert_eq!(read_regular(dir.path(), 100).unwrap_err().code, "W0009");
        for length in [2, 4] {
            let file = open_regular(&path).unwrap().0;
            assert_eq!(read_sized(file, length, 5).unwrap_err().code, "W0009");
        }
    }

    #[cfg(unix)]
    #[test]
    fn opened_leaves_refuse_links_fifos_and_devices() {
        let dir = Scratch::new(&std::env::temp_dir()).unwrap();
        let path = dir.path().join("proof");
        let link = dir.path().join("link");
        fs::write(&path, b"abc").unwrap();
        std::os::unix::fs::symlink(&path, &link).unwrap();
        assert!(open_regular(&link).is_err());
        assert!(open_regular(Path::new("/dev/null")).is_err());
        let fifo = dir.path().join("fifo");
        assert!(Command::new("mkfifo")
            .arg(&fifo)
            .status()
            .unwrap()
            .success());
        assert!(open_regular(&fifo).is_err());
        assert!(read_regular(&fifo, 10).is_err());
    }

    fn output(stdout: &str, stderr: &str) -> Output {
        Output {
            ok: false,
            code: Some(1),
            stdout: stdout.as_bytes().to_vec(),
            stderr: stderr.as_bytes().to_vec(),
        }
    }

    #[test]
    fn producer_seconds_accepts_only_bounded_positive_durations() {
        for seconds in [1, 120, 600, 1800] {
            assert_eq!(
                watchdog_limit(Some(&seconds.to_string()), None),
                Duration::from_secs(seconds)
            );
        }
        for invalid in [
            None,
            Some(""),
            Some("0"),
            Some("-1"),
            Some("1801"),
            Some("1.5"),
            Some("18446744073709551616"),
        ] {
            assert_eq!(watchdog_limit(invalid, None), Duration::from_secs(120));
        }
    }

    #[test]
    fn the_test_hook_can_only_shorten_the_watchdog() {
        assert_eq!(
            watchdog_limit(None, Some("1500")),
            Duration::from_millis(1500)
        );
        assert_eq!(
            watchdog_limit(None, Some("999999999")),
            Duration::from_secs(120)
        );
        assert_eq!(
            watchdog_limit(Some("1"), Some("1500")),
            Duration::from_secs(1)
        );
        assert_eq!(
            watchdog_limit(Some("600"), Some("1500")),
            Duration::from_millis(1500)
        );
        assert_eq!(
            watchdog_limit(Some("600"), Some("soon")),
            Duration::from_secs(600)
        );
    }

    #[test]
    fn frontend_messages_are_positioned_in_the_generated_module() {
        let stderr = concat!(
            r#"{"column":14,"data":"makoto_decreasing could not establish a raw source decrease\ncase raw\n⊢ False","kind":"message","line":10,"severity":"error"}"#,
            "\n",
            r#"{"column":4,"data":"declaration uses 'sorry'","kind":"message","line":7,"severity":"warning"}"#,
            "\nfrontend did not complete with an empty message log\n"
        );
        assert_eq!(
            frontend_messages("MakotoPkg/Defs.lean", stderr.as_bytes()),
            vec![
                "MakotoPkg/Defs.lean:10:14: error: makoto_decreasing could not establish a raw source decrease\ncase raw\n⊢ False".to_string(),
                "MakotoPkg/Defs.lean:7:4: warning: declaration uses 'sorry'".to_string(),
            ]
        );
        // Without a structured message, the frontend's own lines.
        assert_eq!(
            frontend_messages(
                "MakotoPkg/Goals.lean",
                b"frontend did not complete with an empty message log\n"
            ),
            vec!["frontend did not complete with an empty message log".to_string()]
        );
    }

    #[test]
    fn command_line_messages_keep_their_continuation_lines() {
        let out = output(
            "Makoto/Proof/Auto.lean:3:0: error: unknown identifier 'x'\n  more context\n\nMakoto/Proof/Auto.lean:9:2: warning: unused\n",
            "",
        );
        assert_eq!(
            cli_messages("Makoto/Proof/Auto.lean", &out),
            vec![
                "Makoto/Proof/Auto.lean:3:0: error: unknown identifier 'x'\n  more context"
                    .to_string(),
                "Makoto/Proof/Auto.lean:9:2: warning: unused".to_string(),
            ]
        );
        let lake = output(
            "✖ [2/4] Building Frontend\ntrace: x\nerror: ./Frontend.lean:1:0: unknown\nerror: build failed\n",
            "",
        );
        assert_eq!(
            lake_messages(&lake),
            vec![
                "error: ./Frontend.lean:1:0: unknown".to_string(),
                "error: build failed".to_string()
            ]
        );
    }

    #[test]
    fn notes_are_bounded_in_number_and_length() {
        let long = "é".repeat(NOTE_BYTES);
        let notes = bounded_notes(vec![long.clone(); NOTE_COUNT + 3]);
        assert_eq!(notes.len(), NOTE_COUNT + 1);
        assert!(
            notes[0].len() < NOTE_BYTES + 100
                && notes[0].ends_with(&format!("of {} bytes]", long.len()))
        );
        assert_eq!(notes[NOTE_COUNT], "3 further messages not shown");
        assert_eq!(
            bounded_notes(vec!["short".into()]),
            vec!["short".to_string()]
        );
    }
}
