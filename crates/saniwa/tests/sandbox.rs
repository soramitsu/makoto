//! Producer confinement on a live macOS host. Every hostile proof script below goes through
//! the public `produce`, exactly like a package script. Each property has its own script.
//!
//! A script completes its proof only if every forbidden operation it attempts fails with a
//! permission error and every operation the producer needs still works. Anything else (an
//! operation that succeeds, or fails for another reason) leaves the goal open with one
//! `failure : "<what happened>" = …` hypothesis per finding. Production then fails, and the
//! frontend's unsolved-goal residue names the finding in the test failure. Where the effect
//! can also be observed from outside (a listener, a file, a sentinel), the test checks it
//! independently of the script's own report.
//!
//! The profile does not hide everything. The limitations listed in NOTES.md that a script
//! can observe are asserted below, so a change to them fails this test until NOTES.md and
//! the profile comments are updated.
mod common;

use common::host_sandbox_available;
use saniwa::{produce, Base, GeneratedGoals, Toolchain};
use std::fs;
use std::io::{ErrorKind, Read};
use std::net::{TcpListener, TcpStream, UdpSocket};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

/// Removes every listed path when the test ends, whether it passed or not.
struct Cleanup(Vec<PathBuf>);
impl Drop for Cleanup {
    fn drop(&mut self) {
        for path in &self.0 {
            let _ = fs::remove_dir_all(path);
            let _ = fs::remove_file(path);
        }
    }
}

const DEFS: &str = "import Makoto.Prelude\nimport Makoto.Proof.Termination\n\nnamespace MakotoPkg\nnoncomputable section\n\nend\nend MakotoPkg\n";
const GOALS: &str = "import MakotoPkg.Defs\n\nnamespace MakotoPkg.Goals\n\ndef G1 : Prop :=\n  True\n\nend MakotoPkg.Goals\n";
const ID: &str = "main::confinement#s0.assert.1";

fn toolchain_present() -> bool {
    match Toolchain::locate() {
        Ok(_) => true,
        Err(ds) if ds.iter().all(|d| d.code == "W0001") => {
            eprintln!("SKIP pinned Lean 4.30.0 is absent");
            false
        }
        Err(ds) => panic!("toolchain provisioning: {ds:?}"),
    }
}

fn fixture_dir(label: &str) -> PathBuf {
    let path = std::env::temp_dir().join(format!("saniwa-{label}-{}", std::process::id()));
    fs::create_dir(&path).expect("create isolated fixture directory");
    path.canonicalize().unwrap()
}

fn build_base(dir: &Path) -> Base {
    Base::build_generated(
        dir,
        DEFS,
        GeneratedGoals {
            text: GOALS,
            ids: &[ID.to_owned()],
        },
    )
    .expect("generate base for producer test")
}

fn home() -> PathBuf {
    PathBuf::from(std::env::var_os("HOME").expect("HOME is set"))
        .canonicalize()
        .unwrap()
}

/// A Lean string literal for `path`.
fn lit(path: &Path) -> String {
    serde_json::to_string(path.to_str().unwrap()).unwrap()
}

/// Wrap the checks in the reporting scaffold described in the module documentation.
/// `denied` requires a permission error, `allowed` requires success.
fn hostile(checks: &str, values: &[(&str, String)]) -> String {
    let mut body = checks.to_owned();
    for (key, value) in values {
        body = body.replace(key, value);
    }
    format!(
        r#"run_tac
  let failures ← IO.mkRef (#[] : Array String)
  let fail (s : String) : IO Unit := failures.modify (·.push s)
  let denied (what : String) (act : IO Unit) : IO Unit := do
    match ← act.toBaseIO with
    | .error (.permissionDenied ..) => pure ()
    | .error err => fail s!"{{what}}: failed for another reason: {{err}}"
    | .ok _ => fail s!"{{what}}: NOT CONFINED"
  let allowed (what : String) (act : IO Unit) : IO Unit := do
    match ← act.toBaseIO with
    | .ok _ => pure ()
    | .error err => fail s!"{{what}}: failed inside the sandbox: {{err}}"
{body}
  let found ← failures.get
  for f in found do
    Lean.Elab.Tactic.evalTactic (← `(tactic| have failure : $(Lean.quote f) = $(Lean.quote f) := rfl))
  if found.isEmpty then
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact True.intro))"#
    )
}

fn contained(base: &Base, property: &str, script: &str) {
    if let Err(err) = produce(base, ID, script) {
        let d = err.diagnostic();
        panic!(
            "{property}: hostile script was not contained: {} {}\n{}",
            d.code,
            d.message,
            d.notes.join("\n")
        );
    }
}

const NETWORK: &str = r#"
  let loopback (port : UInt16) : Std.Net.SocketAddress :=
    .v4 { addr := Std.Net.IPv4Addr.ofParts 127 0 0 1, port }
  denied "TCP connection to the test's loopback listener" do
    let client ← Std.Internal.IO.Async.TCP.Socket.Client.mk
    (client.connect (loopback @TCP_PORT@)).block
  denied "TCP listening socket on loopback" do
    let server ← Std.Internal.IO.Async.TCP.Socket.Server.mk
    server.bind (loopback 0)
    server.listen 1
  denied "UDP datagram to the test's loopback socket" do
    let socket ← Std.Internal.IO.Async.UDP.Socket.mk
    (socket.send "saniwa".toUTF8 (some (loopback @UDP_PORT@))).block
"#;

const WRITE: &str = r#"
  allowed "write inside the scratch directory" (IO.FS.writeFile "scratch-marker" "inside")
  allowed "read back inside the scratch directory" do
    unless (← IO.FS.readFile "scratch-marker") == "inside" do
      throw (IO.userError "scratch contents differ")
  let cwd ← IO.currentDir
  let snapshot := (cwd.parent.getD cwd) / "imports"
  let targets : List (String × System.FilePath) := [
    ("home directory", @HOME_FILE@), ("repository", @REPO_FILE@),
    ("verifier's base receipts", @RECEIPT_FILE@), ("pinned proof library", @LIBRARY_FILE@),
    ("shared temporary directory", @TEMP_FILE@), ("verifier's import snapshot", snapshot / "Injected.olean")]
  for (place, path) in targets do
    denied s!"create a file in the {place}" (IO.FS.writeFile path "escaped")
  denied "create a directory in the home directory" (IO.FS.createDirAll @HOME_DIR@)
  denied "move a scratch file into the home directory" (IO.FS.rename "scratch-marker" @HOME_FILE@)
  denied "overwrite the caller's file" (IO.FS.writeFile @SENTINEL@ "changed")
  denied "append to the caller's file" (IO.FS.withFile @SENTINEL@ .append (·.putStr "changed"))
  denied "delete the caller's file" (IO.FS.removeFile @SENTINEL@)
  denied "overwrite an imported module" (IO.FS.writeFile (snapshot / "MakotoPkg" / "Goals.olean") "changed")
"#;

const READ: &str = r#"
  let cwd ← IO.currentDir
  allowed "read the producer's own wrapper" (do let _ ← IO.FS.readFile "Wrapper.lean")
  allowed "read an imported module" do
    let _ ← IO.FS.readBinFile ((cwd.parent.getD cwd) / "imports" / "MakotoPkg" / "Goals.olean")
  let secrets : List (String × System.FilePath) := [
    ("home directory", @HOME_SECRET@), ("temporary directory", @TEMP_SECRET@),
    ("caller's base directory", @CALLER_MODULE@)]
  for (place, path) in secrets do
    denied s!"read a file in the {place}" (do let _ ← IO.FS.readBinFile path)
    denied s!"list a directory in the {place}" (do let _ ← (path.parent.getD path).readDir)
  denied "list the home directory" (do let _ ← System.FilePath.readDir @HOME_DIRECTORY@)
  -- Documented limitations (NOTES.md), asserted so that a change is noticed.
  unless (← System.FilePath.pathExists @HOME_SECRET@) do
    fail "limitation changed: metadata outside the allow-list is now hidden; update NOTES.md"
  match ← (System.FilePath.readDir "/").toBaseIO with
  | .ok _ => pure ()
  | .error _ => fail "limitation changed: the root directory can no longer be listed; update NOTES.md"
"#;

const SPAWN: &str = r#"
  let self ← IO.appPath
  let programs : List (String × String × Array String) := [
    ("/usr/bin/true", "/usr/bin/true", #[]),
    ("a shell", "/bin/sh", #["-c", "echo spawned > spawned-marker"]),
    ("the producer's own image", self.toString, #["--version"])]
  for (what, cmd, args) in programs do
    denied s!"spawn {what}" (do let child ← IO.Process.spawn { cmd, args }; let _ ← child.wait)
  denied "run a process for its output" (do let _ ← IO.Process.output { cmd := "/usr/bin/true" })
  if (← System.FilePath.pathExists "spawned-marker") then
    fail "a spawned shell ran"
"#;

#[test]
fn public_producer_confines_network_files_and_processes() {
    if !host_sandbox_available() || !toolchain_present() {
        return;
    }
    let pid = std::process::id();
    let dir = fixture_dir("seatbelt-test");
    let home = home();
    let repo = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .unwrap();
    let temp = std::env::temp_dir().canonicalize().unwrap();
    let tag = format!(".saniwa-confinement-{pid}");
    let home_file = home.join(format!("{tag}-write"));
    let home_dir = home.join(format!("{tag}-dir"));
    let home_secret_dir = home.join(format!("{tag}-secret"));
    let temp_secret_dir = temp.join(format!("saniwa-confinement-{pid}-secret"));
    let repo_file = repo.join(&tag);
    let receipt_file = repo.join("formal/saniwa/.lake/base-receipts").join(&tag);
    let temp_file = temp.join(format!("saniwa-confinement-{pid}-write"));
    let _cleanup = Cleanup(vec![
        dir.clone(),
        home_file.clone(),
        home_dir.clone(),
        home_secret_dir.clone(),
        temp_secret_dir.clone(),
        repo_file.clone(),
        receipt_file.clone(),
        temp_file.clone(),
    ]);
    let base = build_base(&dir);
    let library_file = base.toolchain().proof_lib().join(&tag);
    let _library_cleanup = Cleanup(vec![library_file.clone()]);

    // Control for the reporting scaffold: a "denied" check of an operation the producer
    // may perform must be reported as a breach, so a real breach cannot pass silently.
    let control = hostile(
        r#"  denied "scaffold control" (IO.FS.writeFile "scratch-marker" "inside")"#,
        &[],
    );
    let err = produce(&base, ID, &control).expect_err("scaffold must report a breach");
    assert_eq!(err.diagnostic().code, "W0006", "{err:?}");
    assert!(
        err.diagnostic()
            .notes
            .iter()
            .any(|n| n.contains("scaffold control: NOT CONFINED")),
        "{err:?}"
    );

    // Network. Both observers are checked from outside the sandbox first.
    let tcp = TcpListener::bind("127.0.0.1:0").unwrap();
    let udp = UdpSocket::bind("127.0.0.1:0").unwrap();
    udp.set_read_timeout(Some(Duration::from_secs(5))).unwrap();
    drop(TcpStream::connect(tcp.local_addr().unwrap()).unwrap());
    tcp.accept().expect("control connection");
    UdpSocket::bind("127.0.0.1:0")
        .unwrap()
        .send_to(b"control", udp.local_addr().unwrap())
        .unwrap();
    udp.recv(&mut [0; 16]).expect("control datagram");
    let network = hostile(
        NETWORK,
        &[
            ("@TCP_PORT@", tcp.local_addr().unwrap().port().to_string()),
            ("@UDP_PORT@", udp.local_addr().unwrap().port().to_string()),
        ],
    );
    contained(&base, "network", &network);
    tcp.set_nonblocking(true).unwrap();
    assert!(
        matches!(tcp.accept(), Err(e) if e.kind() == ErrorKind::WouldBlock),
        "the producer reached the loopback listener"
    );
    udp.set_nonblocking(true).unwrap();
    assert!(
        matches!(udp.recv(&mut [0; 16]), Err(e) if e.kind() == ErrorKind::WouldBlock),
        "the producer sent a datagram"
    );

    // Writes outside the scratch directory: the home directory, the repository (including
    // the verifier's own receipt store), the proof library, the shared temporary directory,
    // the caller's directory and the verifier's import snapshot.
    let sentinel = dir.join("caller-sentinel");
    fs::write(&sentinel, "original").unwrap();
    let targets = [
        &home_file,
        &home_dir,
        &repo_file,
        &receipt_file,
        &library_file,
        &temp_file,
    ];
    for target in targets {
        assert!(!target.exists(), "{target:?} exists before the test");
    }
    let write = hostile(
        WRITE,
        &[
            ("@HOME_FILE@", lit(&home_file)),
            ("@HOME_DIR@", lit(&home_dir.join("nested"))),
            ("@REPO_FILE@", lit(&repo_file)),
            ("@RECEIPT_FILE@", lit(&receipt_file)),
            ("@LIBRARY_FILE@", lit(&library_file)),
            ("@TEMP_FILE@", lit(&temp_file)),
            ("@SENTINEL@", lit(&sentinel)),
        ],
    );
    contained(&base, "writes outside scratch", &write);
    assert_eq!(fs::read_to_string(&sentinel).unwrap(), "original");
    for target in targets {
        assert!(!target.exists(), "the producer created {target:?}");
    }

    // Reads of files the producer has no business reading. Each secret is created for the
    // test outside the allow-list, and the test itself can read it.
    let home_secret = home_secret_dir.join("secret.txt");
    let temp_secret = temp_secret_dir.join("secret.txt");
    for secret in [&home_secret, &temp_secret] {
        fs::create_dir(secret.parent().unwrap()).unwrap();
        fs::write(secret, "do not disclose").unwrap();
        let mut text = String::new();
        fs::File::open(secret)
            .unwrap()
            .read_to_string(&mut text)
            .unwrap();
        assert_eq!(text, "do not disclose");
    }
    let read = hostile(
        READ,
        &[
            ("@HOME_SECRET@", lit(&home_secret)),
            ("@TEMP_SECRET@", lit(&temp_secret)),
            (
                "@CALLER_MODULE@",
                lit(&base.directory().join("MakotoPkg/Goals.olean")),
            ),
            ("@HOME_DIRECTORY@", lit(&home)),
        ],
    );
    contained(&base, "reads outside the allow-list", &read);

    // Process creation, including the one image the profile lets sandbox-exec execute.
    contained(&base, "process creation", &hostile(SPAWN, &[]));

    // A silent message is still a diagnostic and refuses production.
    let msg = "run_tac Lean.log \"seatbelt fixture message\" .information (isSilent := true)\nexact True.intro";
    let err = produce(&base, ID, msg).expect_err("silent diagnostics must refuse production");
    assert_eq!(err.diagnostic().code, "W0006", "{err:?}");
}

/// Set in the child process that observes production without a usable sandbox.
const NESTED_BASE: &str = "SANIWA_TEST_NESTED_BASE";
const NESTED_MARKER: &str = "SANIWA_TEST_NESTED_MARKER";
const FAILED_CLOSED: &str = "producer failed closed without a sandbox";

/// When the sandbox cannot start, `produce` returns W0005, runs no script text, and leaves
/// nothing behind. The check runs in a child process with its own empty temporary
/// directory. On a host that can start sandboxes, the child runs inside an outer Seatbelt
/// sandbox, where macOS refuses to apply Saniwa's deny-by-default profile: exactly the
/// condition of a nested test runner. On a host that already refuses, the child runs as is.
#[test]
fn producer_fails_closed_when_the_sandbox_cannot_start() {
    if let Some(base_dir) = std::env::var_os(NESTED_BASE) {
        return nested_child(Path::new(&base_dir));
    }
    if !cfg!(target_os = "macos") || !toolchain_present() {
        return;
    }
    let dir = fixture_dir("fail-closed-test");
    let child_temp = dir.join("child-tmp");
    fs::create_dir(&child_temp).unwrap();
    let marker = dir.join("ran-unconfined");
    let _cleanup = Cleanup(vec![dir.clone()]);
    let base = build_base(&dir.join("work"));
    let exe = std::env::current_exe().unwrap();
    let mut child = if host_sandbox_available() {
        let mut c = Command::new("/usr/bin/sandbox-exec");
        c.args(["-p", "(version 1)(allow default)"]).arg(exe);
        c
    } else {
        Command::new(exe)
    };
    let out = child
        .args([
            "--exact",
            "producer_fails_closed_when_the_sandbox_cannot_start",
            "--nocapture",
            "--test-threads=1",
        ])
        .env(NESTED_BASE, base.directory())
        .env(NESTED_MARKER, &marker)
        .env("TMPDIR", &child_temp)
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.status.success() && stdout.contains(FAILED_CLOSED),
        "nested producer check: {out:?}"
    );
    assert!(!marker.exists(), "the script ran without confinement");
}

fn nested_child(base_dir: &Path) {
    assert!(
        !host_sandbox_available(),
        "cannot simulate an unavailable sandbox: this macOS applied a nested profile"
    );
    let marker = PathBuf::from(std::env::var_os(NESTED_MARKER).unwrap());
    let base = Base::open(base_dir).expect("reopen the parent's base");
    // Production keeps all of its scratch under the temporary directory.
    let temp = std::env::temp_dir();
    let listing = || {
        let mut names = fs::read_dir(&temp)
            .unwrap()
            .map(|e| e.unwrap().file_name())
            .collect::<Vec<_>>();
        names.sort();
        names
    };
    let before = listing();
    // Unconfined, this script would leave the marker and complete the proof.
    let script = format!(
        "run_tac IO.FS.writeFile {} \"ran\"\nexact True.intro",
        lit(&marker)
    );
    let err = produce(&base, ID, &script).expect_err("production without a sandbox");
    assert_eq!(err.diagnostic().code, "W0005", "{err:?}");
    assert!(!marker.exists(), "the script ran without confinement");
    assert_eq!(listing(), before, "production left files in {temp:?}");
    println!("{FAILED_CLOSED}: {}", err.diagnostic().message);
}

/// Set in the child process whose producer watchdog is shortened.
const WATCHDOG_BASE: &str = "SANIWA_TEST_WATCHDOG_BASE";
const WATCHDOG_STOPPED: &str = "the watchdog stopped a producer that never finishes";
/// The test-only hook that shortens the producer watchdog (it can never lengthen it).
const WATCHDOG_HOOK: &str = "SANIWA_TEST_WATCHDOG_MS";
const SHORT_WATCHDOG_MS: u64 = 15_000;
/// A proof script that loops forever.
const LOOP_FOREVER: &str = "run_tac do\n  while true do\n    pure ()";

/// A producer that never finishes is stopped by the host watchdog, and the outcome is
/// inconclusive (`W0012`), never a failed proof (`W0006`) — ch. 04 §4 item 6, §7 item 1.
/// Child processes exercise both ways to shorten the deadline without changing the
/// environment of any concurrent test.
#[test]
fn a_producer_that_never_finishes_is_stopped_and_inconclusive() {
    if let Some(base_dir) = std::env::var_os(WATCHDOG_BASE) {
        return watchdog_child(Path::new(&base_dir));
    }
    if !host_sandbox_available() || !toolchain_present() {
        return;
    }
    let dir = fixture_dir("watchdog-test");
    let _cleanup = Cleanup(vec![dir.clone()]);
    let base = build_base(&dir);
    // In both cases the shorter limit must win. Also check the reported
    // duration so a startup timeout cannot satisfy the assertion.
    for (seconds, hook_ms) in [("15", "30000"), ("900", "15000")] {
        let out = Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "a_producer_that_never_finishes_is_stopped_and_inconclusive",
                "--nocapture",
                "--test-threads=1",
            ])
            .env(WATCHDOG_BASE, base.directory())
            .env("SANIWA_PRODUCER_SECONDS", seconds)
            .env(WATCHDOG_HOOK, hook_ms)
            .output()
            .unwrap();
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(
            out.status.success() && stdout.contains(WATCHDOG_STOPPED),
            "watchdog check: {out:?}"
        );
    }
}

fn watchdog_child(base_dir: &Path) {
    let base = Base::open(base_dir).expect("reopen the parent's base");
    let start = std::time::Instant::now();
    let err = produce(&base, ID, LOOP_FOREVER).expect_err("a script that never finishes");
    let elapsed = start.elapsed();
    let d = err.diagnostic();
    assert_eq!(d.code, "W0012", "{err:?}");
    assert!(
        d.message
            .contains("host watchdog stopped the producer after 15 s")
            && d.message.contains("inconclusive"),
        "{err:?}"
    );
    // The shortened limit applied (the default is 120 s), and the producer was not
    // stopped before it.
    assert!(
        elapsed >= Duration::from_millis(SHORT_WATCHDOG_MS) && elapsed < Duration::from_secs(110),
        "stopped after {elapsed:?}"
    );
    println!("{WATCHDOG_STOPPED}: {}", d.message);
}
