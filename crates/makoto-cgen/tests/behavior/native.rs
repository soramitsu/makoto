//! Compile generated C as a test executable with optimizer or sanitizer flags.
use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU32, Ordering};

#[cfg(windows)]
#[path = "../support/windows_clang.rs"]
pub(crate) mod windows_clang;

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
        let mut cc = windows_clang::command();
        // The MSVC runtime lacks the __cpu_model used by Clang's dynamic
        // PCLMUL check. Select the CRC variant on the executing test host.
        #[cfg(target_arch = "x86_64")]
        if std::is_x86_feature_detected!("pclmulqdq") {
            cc.arg("-mpclmul");
        } else {
            cc.args(["-DMK_CRC64_TEST_PORTABLE", "-DMK_CCITT_TEST_PORTABLE"]);
        }
        // The test runs portable C under the MSVC CRT. Match the byte streams
        // provided by the freestanding Windows recipe before main starts.
        fs::write(dir.0.join("streams.c"), include_str!("../support/streams.c")).unwrap();
        cc.arg("streams.c");
        (cc, "program.exe")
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
        #[cfg(windows)]
        windows_clang::sanitize(&mut cc);
        #[cfg(not(windows))]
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
