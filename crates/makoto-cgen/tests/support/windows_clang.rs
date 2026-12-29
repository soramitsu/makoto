//! Compiler for generated-C tests only. Release builds use recipe::windows.
use std::path::PathBuf;
use std::process::Command;

pub(crate) fn compiler() -> Command {
    let path = std::env::var_os("MAKOTO_TEST_CLANG")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from(r"C:\Program Files\LLVM\bin\clang.exe"));
    // Each test changes its working directory before spawning Clang.
    assert!(
        path.is_absolute(),
        "MAKOTO_TEST_CLANG must be an absolute path"
    );
    let mut cc = Command::new(path);
    cc.arg(format!("--target={}-pc-windows-msvc", std::env::consts::ARCH))
        .arg("-D_CRT_SECURE_NO_WARNINGS");
    cc
}

pub(crate) fn command() -> Command {
    let mut cc = compiler();
    cc.arg("-fuse-ld=lld");
    cc
}

// The pinned tools on both Windows architectures include no ASan runtime.
pub(crate) fn sanitize(cc: &mut Command) {
    cc.args([
        "-fsanitize=undefined",
        "-fsanitize-trap=all",
        "-fno-omit-frame-pointer",
    ]);
}
