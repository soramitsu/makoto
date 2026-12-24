//! Exercise the actual measured compiler, linker and runtime on each Linux target.
#![cfg(all(
    target_os = "linux",
    any(target_arch = "aarch64", target_arch = "x86_64")
))]

use makoto_cgen::{recipe, HostLibraries, HostNeeds, HostPrefixes, Recipe, Target};
use std::{fs, process::Command};

#[test]
#[ignore = "requires Debian-style Clang, LLD, compiler-rt and musl development inputs"]
fn measured_runtime_reproduces_and_runs() {
    let target = Target::native().unwrap();
    let recipe = Recipe::for_target(target).unwrap();
    let needs = HostNeeds::thread();
    let libraries = HostLibraries::measure(needs, &HostPrefixes::from_environment()).unwrap();
    assert!(recipe
        .clone()
        .with_services_runtime(libraries.clone())
        .is_err());
    let inventory = libraries.inventoried(needs, &recipe).unwrap();
    let measured = recipe
        .clone()
        .with_services_runtime(inventory.clone())
        .unwrap();
    assert_ne!(measured.digest(), recipe.digest());
    assert!(measured
        .clone()
        .with_services_runtime(inventory.clone())
        .is_err());
    let (id, abi) = match target {
        Target::Arm64LinuxMusl => ("cc-linux-arm64-musl/2", "context-switch-arm64/1"),
        Target::X86_64LinuxMusl => ("cc-linux-x86_64-musl/2", "context-switch-x86_64/1"),
        _ => unreachable!(),
    };
    assert_eq!(measured.id(), id);
    assert!(inventory
        .runtime_components()
        .iter()
        .any(|(name, _)| *name == abi));
    assert!(inventory
        .runtime_components()
        .iter()
        .any(|(name, _)| *name == "mimalloc/3.0.1"));
    // Check the no-link directory contract with the measured static runtime.
    // A final symlink must give ELOOP, while an ordinary file gives ENOTDIR.
    // The generated-C include set omits errno.h. Both Linux ABIs use these values.
    let source = r#"#include <stdint.h>
enum { ENOTDIR = 20, ELOOP = 40 };
extern int64_t mk_os_steady_ms(void);
extern int64_t mk_os_open(const uint8_t *, uint64_t, uint64_t, uint8_t);
extern int64_t mk_os_close(int64_t);
static int64_t directory(const char *path) {
    uint64_t n = 0;
    while (path[n]) ++n;
    return mk_os_open((const uint8_t *)path, n, n, 7);
}
int main(int argc, char **argv) {
    if (argc != 4 || mk_os_steady_ms() < 0) return 1;
    int64_t handle = directory(argv[1]);
    if (handle < 1 || mk_os_close(handle)) return 2;
    if (directory(argv[2]) != -ELOOP) return 3;
    if (directory(argv[3]) != -ENOTDIR) return 4;
    return 0;
}
"#;
    let root = std::env::temp_dir().join(format!("makoto-services-{}", std::process::id()));
    fs::create_dir(&root).unwrap();
    assert!(recipe::build(source, &recipe, &root.join("without-runtime")).is_err());
    let a = recipe::build(source, &measured, &root.join("first")).unwrap();
    let b = recipe::build(source, &measured, &root.join("second")).unwrap();
    assert_eq!(a.digest, b.digest);
    assert_eq!(fs::read(&a.path).unwrap(), fs::read(&b.path).unwrap());
    let directory = root.canonicalize().unwrap();
    let link = directory.join("link");
    std::os::unix::fs::symlink(&directory, &link).unwrap();
    let status = Command::new(&a.path)
        .args([directory, link, b.path.canonicalize().unwrap()])
        .status()
        .unwrap();
    assert!(
        status.success(),
        "measured runtime probe exited with {status}"
    );
    fs::remove_dir_all(root).unwrap();
}
