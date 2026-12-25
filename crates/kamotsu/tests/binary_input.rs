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

/// How long to wait for a line before the child counts as hung. The first line also covers
/// the interpreter's start, in which it proves the package again. A check without stored
/// witnesses took five seconds on a heavily loaded machine. A start that also trimmed the
/// user's witness store took more than five minutes, so the interpreter here uses no store.
/// A response that is held back never arrives, because the input stays open.
const HUNG: Duration = Duration::from_secs(300);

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
            rx.recv_timeout(HUNG).unwrap(),
            format!("{byte} {} {}", 10_000_000_000_000_000_000u64 + u64::from(byte), i64::MIN + i64::from(byte))
        );
    }
    drop(input);
    assert_eq!(rx.recv_timeout(HUNG).unwrap(), "end");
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
    // Without a setting, the interpreter would use the witness store below this directory.
    let user_cache = dir.path().join("user-cache");
    let interpreter = || {
        let mut command = Command::new(env!("CARGO_BIN_EXE_kamotsu"));
        command
            .current_dir(dir.path())
            .env("ELAN_HOME", dir.path().join("absent-elan"))
            .env("KAMOTSU_EVIDENCE_CACHE", "off")
            .env("XDG_CACHE_HOME", &user_cache)
            .arg("run");
        command
    };
    exercise_command(interpreter());
    #[cfg(unix)]
    read_error(interpreter(), &dir);
    // A run creates the store it uses, even if it finds or keeps no witness there.
    assert!(!user_cache.exists(), "the interpreter used the user's witness store");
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
    let args = ["build", "--release", "--unreviewed", "--native-proofs"];
    let built = kamotsu(pkg, &args);
    assert_eq!(built.code, 0, "{}", built.summary());
    let executable = "target/release/echo_bytes";
    let certificate = "target/release/echo_bytes.ofuda";
    let verify = || kamotsu(pkg, &["verify", "--unreviewed", certificate, executable]);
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

const READER: &str = r#"
pub fn next_byte() -> u32 uses io {
    match read_byte() { Some(b) => b as u32, None => 256u32 }
}
"#;

fn reader_program(main: &str) -> makoto_core::Program {
    let source = format!("{READER}\n{main}");
    let options = makoto_front::Options {
        package: "input".into(),
        granted: None,
    };
    makoto_front::check_package(&[("src/main.mkt", source.as_bytes())], &options)
        .unwrap()
        .program
}

#[test]
fn stdin_fast_path_is_scoped_to_standalone_entries_without_external_host_calls() {
    use makoto_cgen::{Mode, emit_c, emit_library, emit_test_suite};
    let ordinary = reader_program("fn main() uses io { let b = next_byte(); }");
    let host = reader_program(
        r#"fn main() uses io {
        let mut name = [0u8; 8];
        let n = os_arg(0, &mut name);
        let b = next_byte();
    }"#,
    );
    let modules = ["main".to_string()].into_iter().collect();
    for mode in [Mode::Checked, Mode::Release] {
        assert!(emit_c(&ordinary, mode).unwrap().contains("getc_unlocked"));
        let library = emit_library(&ordinary, mode, &modules, false).unwrap();
        assert!(!library.contains("getc_unlocked"));
        assert!(library.contains("fgetc(stdin)"));
    }
    let external = emit_c(&host, Mode::Checked).unwrap();
    let harness = emit_test_suite(&ordinary, &[ordinary.entry.unwrap()]).unwrap();
    for borrowed in [external, harness] {
        assert!(!borrowed.contains("getc_unlocked"));
        assert!(borrowed.contains("fgetc(stdin)"));
    }
}

#[cfg(unix)]
#[test]
fn compiled_reads_preserve_stream_position_refills_and_repeated_eof() {
    use makoto_cgen::{Mode, emit_c, emit_library_pair};
    let p = reader_program(
        r#"fn main() -> u8 uses io {
        let mut count = 0u32;
        let mut hash = 0u32;
        while count < 200000u32 invariant count <= 200000u32 decreases 200000u32 - count {
            let b = next_byte();
            if b == 256 {
                print_uint(count as u64); println();
                print_uint(hash as u64); println();
                print_uint(next_byte() as u64); println();
                return 37;
            }
            hash = (hash *% 257u32) +% b;
            count += 1;
        }
        1
    }"#,
    );
    let host = r#"
#include "reader.h"
#include <stdio.h>
int main(void) {
    static char buffer[37];
    if (setvbuf(stdin, buffer, _IOFBF, sizeof buffer)) return 1;
    for (unsigned i=0; i<131089; ++i) {
        unsigned expected = (i*151 + (i>>8)) & 255;
        // The host and two successive calls into the library share one FILE position.
        int actual = i%3==0 ? fgetc(stdin) : (int)makoto_5input_4main_next_byte();
        if (actual != (int)expected) return 2;
    }
    if (makoto_5input_4main_next_byte()!=256 || fgetc(stdin)!=EOF || !feof(stdin)) return 3;
    if (makoto_5input_4main_next_byte()!=256 || ferror(stdin)) return 4;
    // Pushing a byte back clears EOF. A subsequent host seek restores normal reading.
    if (ungetc(255,stdin)!=255 || makoto_5input_4main_next_byte()!=255) return 5;
    if (fseek(stdin,1,SEEK_SET) || makoto_5input_4main_next_byte()!=151) return 6;
    return 0;
}
"#;
    let dir = Dir::new("compiled-input");
    let file = dir.path().join("data");
    let bytes: Vec<u8> = (0u32..131089).map(|i| (i * 151 + (i >> 8)) as u8).collect();
    let hash = bytes
        .iter()
        .fold(0u32, |h, b| h.wrapping_mul(257).wrapping_add(u32::from(*b)));
    fs::write(&file, &bytes).unwrap();
    fs::write(dir.path().join("reader_host.c"), host).unwrap();
    let modules = ["main".to_string()].into_iter().collect();
    for mode in [Mode::Checked, Mode::Release] {
        let (c, header) = emit_library_pair(&p, mode, &modules).unwrap();
        fs::write(dir.path().join("reader.c"), c).unwrap();
        fs::write(dir.path().join("reader.h"), header).unwrap();
        fs::write(dir.path().join("app.c"), emit_c(&p, mode).unwrap()).unwrap();
        for (name, sources) in [
            ("app", &["app.c"][..]),
            ("host", &["reader.c", "reader_host.c"][..]),
        ] {
            let cc = Command::new("cc")
                .current_dir(dir.path())
                .args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"])
                .args(sources)
                .args(["-o", name])
                .output()
                .unwrap();
            assert!(
                cc.status.success(),
                "{}",
                String::from_utf8_lossy(&cc.stderr)
            );
            let exe = dir.path().join(name);
            let out = Command::new(&exe)
                .stdin(fs::File::open(&file).unwrap())
                .output()
                .unwrap();
            if name == "app" {
                assert_eq!(out.status.code(), Some(37), "{mode:?} {out:?}");
                assert_eq!(
                    out.stdout,
                    format!("{}\n{hash}\n256\n", bytes.len()).as_bytes()
                );
                let empty = Command::new(exe).stdin(Stdio::null()).output().unwrap();
                assert_eq!(empty.status.code(), Some(37));
                assert_eq!(empty.stdout, b"0\n0\n256\n");
            } else {
                assert!(out.status.success(), "{mode:?} {out:?}");
            }
        }
    }
}
