//! The positive counterpart of S2-25. Save the receive outcome, close the
//! stream exactly once, then propagate any receive error.
mod common;
mod services_common;

use common::{assert_qualifications, require, Dir, NATIVE_RELEASE_TOOLS};
use services_common::{k, released_and_verified, write_policy};
use std::fs;
use std::io::{ErrorKind, Read, Write};
use std::net::{Ipv4Addr, Shutdown, TcpListener};
use std::path::Path;
use std::process::Command;
use std::time::{Duration, Instant};

const CLIENT: &str = r#"use std::net;

fn read_one() -> Result<u8, i64>
    uses net
{
    let host: [u8; 9] = [49u8, 50, 55, 46, 48, 46, 48, 46, 49];
    let s = net::connect(&host, PORT, 3000)?;
    let mut buf: [u8; 1] = [0u8; 1];
    let outcome = s.recv(&mut buf, u64::MAX);
    let closed: i64 = s.close();
    let n: usize = outcome?;
    if closed != 0 { Err(closed) } else if n == 1 { Ok(buf[0]) } else { Ok(0) }
}

fn main() -> u8
    uses net
{
    match read_one() {
        Ok(b) => b,
        Err(_) => 255,
    }
}
"#;

fn client(port: u16, grant: bool) -> Dir {
    let pkg = Dir::new("linear-tcp");
    let manifest = format!(r#"[package]
name = "linear_tcp"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[verification]
memory_safety = "required"
arithmetic_safety = "required"
functional_correctness = "required"
concurrency_safety = "required"
verified_dependencies = true
verified_codegen = false
allow_unproven_assumptions = false

[capabilities]
net = {grant}
"#);
    fs::write(pkg.path().join("Kamotsu.toml"), manifest).unwrap();
    fs::create_dir(pkg.path().join("src")).unwrap();
    fs::write(pkg.path().join("src/main.mkt"), CLIENT.replace("PORT", &port.to_string())).unwrap();
    pkg
}

#[test]
fn importing_net_does_not_grant_network_access() {
    let pkg = client(1234, false);
    let denied = k(pkg.path(), &["check"]);
    assert_eq!(denied.code, 1, "{}", denied.summary());
    assert!(denied.has_error("E0701"), "{}", denied.summary());
}

#[test]
fn the_interpreter_reports_native_only_network_examples() {
    let pkg = client(1234, true);
    let checked = k(pkg.path(), &["check"]);
    assert_eq!(checked.code, 0, "{}", checked.summary());
    let run = k(pkg.path(), &["test"]);
    assert_eq!(run.code, 1, "{}", run.summary());
    assert!(run.messages_of("K0507").iter().any(|m| m.contains("os_connect requires checked native execution")), "{}", run.summary());
}

fn loopback(listener: &TcpListener, binary: &Path, bytes: &[u8], expected: i32) {
    let mut child = Command::new(binary).spawn().unwrap();
    let limit = Duration::from_secs(20);
    let deadline = Instant::now() + limit;
    let mut served = false;
    loop {
        if !served {
            match listener.accept() {
                Ok((mut peer, _)) => {
                    // Some hosts inherit the listener's nonblocking flag.
                    peer.set_nonblocking(false).unwrap();
                    peer.set_write_timeout(Some(limit)).unwrap();
                    peer.set_read_timeout(Some(limit)).unwrap();
                    peer.write_all(bytes).unwrap();
                    peer.shutdown(Shutdown::Write).unwrap();
                    assert_eq!(peer.read(&mut [0]).unwrap(), 0, "client did not close its stream");
                    served = true;
                }
                Err(e) if e.kind() == ErrorKind::WouldBlock => {}
                Err(e) => panic!("accept failed: {e}"),
            }
        }
        if let Some(status) = child.try_wait().unwrap() {
            assert_eq!(status.code(), Some(expected));
            assert!(served, "client exited before connecting");
            break;
        }
        if Instant::now() >= deadline {
            let _ = child.kill();
            let _ = child.wait();
            panic!("TCP client timed out");
        }
        std::thread::sleep(Duration::from_millis(5));
    }
}

#[test]
#[ignore = "requires the host native release tools and a local loopback socket"]
fn linear_tcp_release_verifies_and_reads_loopback() {
    require(&[&NATIVE_RELEASE_TOOLS]);
    let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
    listener.set_nonblocking(true).unwrap();
    let dir = client(listener.local_addr().unwrap().port(), true);
    let pkg = dir.path();
    let policy = write_policy(pkg, &["net"], None);
    released_and_verified(pkg, "linear_tcp", policy);
    let binary = pkg.join("target/release/linear_tcp");
    let ofuda = pkg.join("target/release/linear_tcp.ofuda");
    let artifact = fs::read(&binary).unwrap();
    let certificate = fs::read(&ofuda).unwrap();
    let locked = k(pkg, &["build", "--release", "--unreviewed", "--locked"]);
    assert_eq!(locked.code, 0, "{}", locked.summary());
    assert_eq!(fs::read(&binary).unwrap(), artifact);
    assert_eq!(fs::read(&ofuda).unwrap(), certificate);
    loopback(&listener, &binary, &[42], 42);
    loopback(&listener, &binary, &[], 0);
}

#[test]
fn tcp_qualification_names_the_release_tools() {
    assert_qualifications(&["linear_tcp_release_verifies_and_reads_loopback"], &[&NATIVE_RELEASE_TOOLS]);
}
