//! Compile generated C as a test executable with optimizer or sanitizer flags.
use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU32, Ordering};

pub(crate) struct Directory(pub(crate) PathBuf);

impl Directory {
    pub(crate) fn new() -> Self {
        static SEQUENCE: AtomicU32 = AtomicU32::new(0);
        loop {
            let sequence = SEQUENCE.fetch_add(1, Ordering::Relaxed);
            let name = format!("makoto-cgen-behavior-{}-{sequence}", std::process::id());
            let path = std::env::temp_dir().join(name);
            match fs::create_dir(&path) {
                Ok(_) => return Self(path),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => panic!("cannot create test directory: {e}"),
            }
        }
    }
}

impl Drop for Directory {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

pub(crate) fn compile_and_run(source: &str, sanitize: bool) -> Output {
    let dir = Directory::new();
    fs::write(dir.0.join("program.c"), source).unwrap();
    #[cfg(windows)]
    let (mut cc, executable) = {
        let mut clang = Command::new(r"C:\Program Files\LLVM\bin\clang.exe");
        clang
            .arg(format!(
                "--target={}-pc-windows-msvc",
                std::env::consts::ARCH
            ))
            .arg("-fuse-ld=lld");
        (clang, "program.exe")
    };
    #[cfg(not(windows))]
    let (mut cc, executable) = (Command::new("/usr/bin/clang"), "program");
    cc.current_dir(&dir.0).args([
        "-std=c11",
        if sanitize { "-O0" } else { "-O2" },
        if sanitize { "-fno-wrapv" } else { "-fwrapv" },
        "-fno-strict-aliasing",
        "-Wall",
        "-Wextra",
        "-Werror",
    ]);
    if sanitize {
        cc.args([
            "-fsanitize=undefined,address",
            "-fno-sanitize-recover=all",
            "-fno-omit-frame-pointer",
        ]);
    }
    let compiled = cc.args(["program.c", "-o", executable]).output().unwrap();
    assert!(
        compiled.status.success(),
        "clang: {}",
        String::from_utf8_lossy(&compiled.stderr)
    );
    Command::new(dir.0.join(executable))
        .current_dir(&dir.0)
        .env("UBSAN_OPTIONS", "halt_on_error=1")
        .env("ASAN_OPTIONS", "halt_on_error=1")
        .output()
        .unwrap()
}
