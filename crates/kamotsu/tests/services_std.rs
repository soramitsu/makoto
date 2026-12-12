//! The carried modules behind S2-18b and S2-25, including changes to the
//! observations and control flow that distinguish the two sides of each rule.
mod common;
mod services_common;

use common::*;
use services_common::*;
use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
};

const SNAPSHOT: &str = "s2_18b_env_snapshot";
const STREAM: &str = "s2_25_stream_dropped_on_error_path";
const MAIN: &str = "src/main.mkt";

#[test]
fn a_live_read_cannot_reuse_a_snapshot_result() {
    let d = fixture_copy(SNAPSHOT);
    let path = d.path().join(MAIN);
    edit(
        &path,
        r#"s.get(b"HOME", &mut b)"#,
        r#"os_env_get(b"HOME", &mut b)"#,
    );
    let line = line_of(&path, "assert n1 == n2");
    open_exactly(d.path(), &[open(Item::Is("main"), "assert", MAIN, line)]);
}

#[test]
fn a_mutated_key_is_a_new_observation() {
    let d = fixture_copy(SNAPSHOT);
    let path = d.path().join(MAIN);
    edit(
        &path,
        r#"let n1: i64 = s.get(b"HOME", &mut a);"#,
        "let mut name: [u8; 1] = [1u8; 1]; let n1: i64 = s.get(&name, &mut a);",
    );
    edit(
        &path,
        r#"let n2: i64 = s.get(b"HOME", &mut b);"#,
        "name[0] = 2; let n2: i64 = s.get(&name, &mut b);",
    );
    let line = line_of(&path, "assert n1 == n2");
    open_exactly(d.path(), &[open(Item::Is("main"), "assert", MAIN, line)]);
}

// Even the result of connect is linear. A wildcard must not release an
// unexamined stream on a successful connection.
#[test]
fn connect_cannot_discard_a_successful_stream() {
    let d = fixture_copy(STREAM);
    let path = d.path().join(MAIN);
    fs::write(
        &path,
        r#"use std::net;
fn main() uses net {
    match net::connect(b"127.0.0.1", 1321, 5000) {
        Ok(_) => {}
        Err(_) => {}
    }
}
"#,
    )
    .unwrap();
    refused_by_front_end(d.path(), "E0665", line_of(&path, "match net::connect"));
}

// Borrow the stream for recv and close it before propagating a possible
// error. A byte sent by the peer must arrive before a successful return.
fn receiver(port: u16) -> Dir {
    let d = fixture_copy(STREAM);
    fs::write(
        d.path().join(MAIN),
        r#"use std::net;
fn first_byte(s: net::TcpStream) -> Result<u8, i64> uses net {
    let mut buf: [u8; 1] = [0u8; 1];
    let received = s.recv(&mut buf, u64::MAX);
    let status = s.close();
    let count = received?;
    if count == 1 && status == 0 { Ok(buf[0]) } else { Err(status) }
}
fn main() -> u8 uses net {
    match net::connect(b"127.0.0.1", PORT, 5000) {
        Ok(s) => match first_byte(s) { Ok(byte) => byte, Err(e) => 252 },
        Err(e) => 253,
    }
}
"#
        .replace("PORT", &port.to_string()),
    )
    .unwrap();
    d
}

#[test]
fn close_before_propagation_consumes_the_stream_on_both_paths() {
    let d = receiver(1321);
    accepted(d.path());
    let path = d.path().join(MAIN);
    edit(
        &path,
        "let count = received?;",
        "let count = received?; s.close();",
    );
    refused_by_front_end(d.path(), "E0650", line_of(&path, "received?"));
}

/// Qualify the selected standard library alongside its caller. Reachable
/// intrinsics must contribute their own contracts to the verified receipt.
fn release(pkg: &Path, name: &str, capabilities: &[&str], intrinsics: &[&str]) -> PathBuf {
    let policy = write_policy(pkg, capabilities, None);
    released_and_verified(pkg, name, policy);
    let exe = pkg.join("target/release").join(name);
    let ofuda = exe.with_extension("ofuda");
    let bytes = fs::read(&ofuda).unwrap();
    let receipt: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    let operations = receipt["intrinsics"].as_array().unwrap();
    for &intrinsic in intrinsics {
        assert!(
            operations.iter().any(|record| record["name"] == intrinsic),
            "missing {intrinsic}: {operations:?}"
        );
    }
    let program = fs::read(&exe).unwrap();
    let locked = k(pkg, &["build", "--release", "--unreviewed", "--locked"]);
    assert_eq!(locked.code, 0, "{}", locked.summary());
    assert_eq!(fs::read(ofuda).unwrap(), bytes);
    assert_eq!(fs::read(&exe).unwrap(), program);
    exe
}

#[test]
#[ignore = "requires the native release toolchain"]
fn verified_snapshot_replays_the_capture_and_lookup_contracts() {
    require(&[&NATIVE_RELEASE_TOOLS]);
    let d = fixture_copy(SNAPSHOT);
    let exe = release(
        d.path(),
        SNAPSHOT,
        &["env", "alloc"],
        &["vec_env_copy", "env_lookup"],
    );
    for home in ["", "/home/test", "longer than the sixteen byte window"] {
        let status = Command::new(&exe)
            .env_clear()
            .env("HOME", home)
            .status()
            .unwrap();
        assert!(status.success(), "{status}");
    }
}

#[test]
#[ignore = "requires the native release toolchain and loopback"]
fn a_verified_stream_receives_and_closes_on_loopback() {
    use std::{
        io::{Read, Write},
        net::TcpListener,
        time::{Duration, Instant},
    };
    require(&[&NATIVE_RELEASE_TOOLS]);
    let listener = TcpListener::bind(("127.0.0.1", 0)).unwrap();
    let d = receiver(listener.local_addr().unwrap().port());
    let exe = release(
        d.path(),
        STREAM,
        &["net"],
        &["os_connect", "os_recv", "os_net_close"],
    );
    let mut child = Command::new(exe).spawn().unwrap();
    listener.set_nonblocking(true).unwrap();
    let deadline = Instant::now() + Duration::from_secs(10);
    let mut peer = loop {
        match listener.accept() {
            Ok((peer, _)) => break peer,
            Err(e) if e.kind() == std::io::ErrorKind::WouldBlock && Instant::now() < deadline => {
                assert!(
                    child.try_wait().unwrap().is_none(),
                    "early exit before connect"
                );
                std::thread::sleep(Duration::from_millis(10));
            }
            Err(e) => {
                let _ = child.kill();
                let _ = child.wait();
                panic!("accept failed: {e}");
            }
        }
    };
    // On macOS the accepted stream inherits the nonblocking listener mode.
    peer.set_nonblocking(false).unwrap();
    peer.set_read_timeout(Some(Duration::from_secs(10)))
        .unwrap();
    peer.write_all(&[73]).unwrap();
    assert_eq!(peer.read(&mut [0]).unwrap(), 0);
    assert_eq!(child.wait().unwrap().code(), Some(73));
}
