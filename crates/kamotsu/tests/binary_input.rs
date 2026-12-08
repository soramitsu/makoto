//! Proof admission for streaming byte input and runtime I/O across the execution paths.
mod common;

use common::{kamotsu_without_lean as kamotsu, Dir};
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
            Some(b) => {
                print_uint(b as u64); print_str(" ");
                print_uint(10000000000000000000u64 +% (b as u64)); print_str(" ");
                print_int(i64::MIN +% (b as i64)); println();
            },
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

fn exercise_command(mut command: Command) {
    let mut child = command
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
            format!("{byte} {} {}", 10_000_000_000_000_000_000u64 + u64::from(byte), i64::MIN + i64::from(byte))
        );
    }
    drop(input);
    assert_eq!(rx.recv_timeout(Duration::from_secs(20)).unwrap(), "end");
    reader.join().unwrap();
    assert!(rx.try_recv().is_err());
    assert!(child.wait().unwrap().success());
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
    let checked = kamotsu(dir.path(), &["check"]);
    assert_eq!(checked.code, 0, "{}", checked.summary());
    let interpreter = || {
        let mut command = Command::new(env!("CARGO_BIN_EXE_kamotsu"));
        command
            .current_dir(dir.path())
            .env("ELAN_HOME", dir.path().join("absent-elan"))
            .arg("run");
        command
    };
    exercise_command(interpreter());
    #[cfg(unix)]
    read_error(interpreter(), &dir);
}

/// The two tests that build an executable are reported as ignored or as failed on a host
/// without the native tools, and never as passed.
#[test]
fn native_qualifications_never_pass_without_the_native_tools() {
    common::assert_native_qualifications(&[
        "checked_native_streams_binary_bytes",
        "release_replays_streaming_input_and_requires_its_environment_condition",
    ]);
}

#[test]
#[ignore = "requires the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS; run with `-- --ignored`"]
fn checked_native_streams_binary_bytes() {
    common::require_native_tools();
    let dir = package(ECHO);
    let built = kamotsu(dir.path(), &["build"]);
    assert_eq!(built.code, 0, "{}", built.summary());
    let executable = dir.path().join("target/debug/echo_bytes");
    exercise_command(Command::new(&executable));
    #[cfg(unix)]
    read_error(Command::new(&executable), &dir);
}

#[test]
#[ignore = "requires the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS; run with `-- --ignored`"]
fn release_replays_streaming_input_and_requires_its_environment_condition() {
    common::require_native_tools();
    let dir = package(ECHO);
    let pkg = dir.path();
    let args = ["build", "--release", "--native-proofs"];
    let built = kamotsu(pkg, &args);
    assert_eq!(built.code, 0, "{}", built.summary());
    let executable = "target/release/echo_bytes";
    let certificate = "target/release/echo_bytes.ofuda";
    let verify = || kamotsu(pkg, &["verify", certificate, executable]);
    let accepted = verify();
    assert_eq!(accepted.code, 0, "{}", accepted.summary());
    assert_eq!(accepted.record("verify").unwrap()["outcome"], "accepted");
    exercise_command(Command::new(pkg.join(executable)));
    #[cfg(unix)]
    read_error(Command::new(pkg.join(executable)), &dir);

    let path = pkg.join(certificate);
    let mut envelope: serde_json::Value =
        serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    assert_eq!(
        envelope["environment"],
        serde_json::json!(["E-HW", "E-OS", "E-STACK", "E-IO", "E-CC", "E-INPUT"])
    );
    envelope["environment"].as_array_mut().unwrap().pop();
    fs::write(path, makoto_base::to_canonical(&envelope).unwrap()).unwrap();
    let refused = verify();
    assert_eq!(refused.code, 1, "{}", refused.summary());
    assert!(
        refused
            .messages_of("O0701")
            .iter()
            .any(|m| m.contains("environment")),
        "{}",
        refused.summary()
    );
}

#[test]
fn input_requires_the_io_effect_and_zero_arguments() {
    for (source, error) in [
        ("fn main() { let byte = read_byte(); }", "E0700"),
        ("fn main() uses io { let byte = read_byte(0u8); }", "E0504"),
    ] {
        let dir = package(source);
        let check = kamotsu(dir.path(), &["check"]);
        assert_eq!(check.code, 1, "{}", check.summary());
        assert!(
            check
                .messages_of(error)
                .iter()
                .any(|m| m.contains("read_byte")),
            "{}",
            check.summary()
        );
    }
}

#[test]
fn the_compiler_checks_eof_and_independent_bytes() {
    for body in [
        "let byte = read_byte(); match byte { Some(_) => {}, None => { assert false; } };",
        "let a = read_byte(); let b = read_byte(); assert a == b;",
    ] {
        let dir = package(&format!("fn main() uses io {{ {body} }}"));
        let refused = kamotsu(dir.path(), &["run"]);
        assert_eq!(refused.code, 1, "{}", refused.summary());
        assert!(
            refused
                .messages_of("K0201")
                .iter()
                .any(|m| m.contains("(assert)")),
            "{}",
            refused.summary()
        );
        assert!(refused.stdout.is_empty());
    }
}

#[test]
fn an_input_loop_needs_to_decrease_even_when_eof_never_arrives() {
    let dir = package(&ECHO.replace("remaining -= 1;", ""));
    let refused = kamotsu(dir.path(), &["check"]);
    assert_eq!(refused.code, 1, "{}", refused.summary());
    assert!(
        refused
            .messages_of("K0201")
            .iter()
            .any(|m| m.contains("(termination)")),
        "{}",
        refused.summary()
    );
}
