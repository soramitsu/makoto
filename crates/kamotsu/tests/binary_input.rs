//! Checked console input, output visibility and host errors through both CLI backends.
mod common;

use common::{kamotsu, Dir};
use std::{
    fs,
    io::{BufRead, BufReader, Write},
    process::{Command, Stdio},
    sync::mpsc,
    time::Duration,
};

const ECHO: &str = r#"
fn main() uses io {
    let mut remaining: usize = 257;
    while remaining > 0
        invariant remaining <= 257
        decreases remaining
    {
        match read_byte() {
            Some(b) => { print_uint(b as u64); println(); },
            None => { print_str("end"); println(); return; },
        };
        remaining -= 1;
    }
}
"#;

fn package(source: &str) -> Dir {
    let dir = Dir::new("binary-input");
    fs::create_dir(dir.path().join("src")).unwrap();
    fs::write(
        dir.path().join("Kamotsu.toml"),
        r#"[package]
name = "echo_bytes"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.1.0"
[capabilities]
io = true
"#,
    )
    .unwrap();
    fs::write(dir.path().join("src/main.mkt"), source).unwrap();
    dir
}

fn interpreter(dir: &Dir) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_kamotsu"));
    cmd.current_dir(dir.path()).arg("run");
    cmd
}

fn exercise(mut cmd: Command) {
    let mut child = cmd
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut input = child.stdin.take().unwrap();
    let output = child.stdout.take().unwrap();
    let (tx, rx) = mpsc::channel();
    let reader = std::thread::spawn(move || {
        for line in BufReader::new(output).lines() {
            if tx.send(line.unwrap()).is_err() {
                break;
            }
        }
    });
    for byte in 0..=255u8 {
        input.write_all(&[byte]).unwrap();
        // Wait for a complete response before sending another byte. Closing the
        // writer here would hide a buffered println or an eager read to EOF.
        assert_eq!(
            rx.recv_timeout(Duration::from_secs(20)).unwrap(),
            byte.to_string()
        );
    }
    drop(input);
    assert_eq!(rx.recv_timeout(Duration::from_secs(20)).unwrap(), "end");
    assert!(child.wait().unwrap().success());
    reader.join().unwrap();
    assert!(rx.try_recv().is_err());
}

#[cfg(unix)]
fn read_error(mut cmd: Command, dir: &Dir) {
    // Reading a directory fails, unlike reading an empty regular file.
    let output = cmd
        .stdin(fs::File::open(dir.path()).unwrap())
        .output()
        .unwrap();
    assert!(!output.status.success());
    assert!(output.stdout.is_empty());
    assert!(String::from_utf8_lossy(&output.stderr).contains("stdin read failed"));
}

#[test]
fn interpreter_streams_binary_bytes() {
    let dir = package(ECHO);
    exercise(interpreter(&dir));
    #[cfg(unix)]
    read_error(interpreter(&dir), &dir);
}

#[test]
fn checked_native_streams_binary_bytes() {
    require_tools!();
    let dir = package(ECHO);
    let build = kamotsu(dir.path(), &["build"]);
    assert_eq!(build.code, 0, "{}", build.summary());
    let executable = dir.path().join("target/debug/echo_bytes");
    exercise(Command::new(&executable));
    #[cfg(unix)]
    read_error(Command::new(&executable), &dir);
}

#[test]
fn input_requires_the_io_effect_and_zero_arguments() {
    for source in [
        "fn main() { let byte = read_byte(); }",
        "fn main() uses io { let byte = read_byte(0u8); }",
    ] {
        let dir = package(source);
        let check = kamotsu(dir.path(), &["check"]);
        assert_ne!(check.code, 0, "{}", check.summary());
        assert!(check.summary().contains("read_byte"), "{}", check.summary());
    }
}

#[test]
fn input_has_no_release_proof_rule() {
    let dir = package(ECHO);
    let proof = kamotsu(dir.path(), &["prove"]);
    assert!(proof.has_error("U0006"), "{}", proof.summary());
    assert_ne!(proof.code, 0);
}
