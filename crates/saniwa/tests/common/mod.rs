//! Host capability shared by the producer tests.
use std::process::Command;

/// Whether this host lets a process apply a deny-by-default Seatbelt profile at all. The
/// probe uses its own minimal profile and runs only /usr/bin/true, so it is independent of
/// Saniwa's profile: a mistake in that profile must fail the tests, never skip them. The
/// only skip is the refusal macOS gives inside an already sandboxed process.
pub fn host_sandbox_available() -> bool {
    if !cfg!(target_os = "macos") {
        eprintln!("SKIP producer sandbox checks require macOS");
        return false;
    }
    let probe = Command::new("/usr/bin/sandbox-exec")
        .args([
            "-p",
            r#"(version 1)(deny default)(allow process-exec (literal "/usr/bin/true"))(allow file-read* file-map-executable)(allow sysctl-read)"#,
            "/usr/bin/true",
        ])
        .output()
        .expect("launch macOS sandbox capability probe");
    if !probe.status.success()
        && String::from_utf8_lossy(&probe.stderr).trim()
            == "sandbox-exec: sandbox_apply: Operation not permitted"
    {
        eprintln!("SKIP macOS denied sandbox_apply for the capability probe");
        return false;
    }
    assert!(
        probe.status.success(),
        "sandbox capability probe: {probe:?}"
    );
    true
}
