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
    let source = r#"#include <stdint.h>
extern int64_t mk_os_steady_ms(void);
int main(void) { return mk_os_steady_ms() < 0; }
"#;
    let root = std::env::temp_dir().join(format!("makoto-services-{}", std::process::id()));
    fs::create_dir(&root).unwrap();
    assert!(recipe::build(source, &recipe, &root.join("without-runtime")).is_err());
    let a = recipe::build(source, &measured, &root.join("first")).unwrap();
    let b = recipe::build(source, &measured, &root.join("second")).unwrap();
    assert_eq!(a.digest, b.digest);
    assert_eq!(fs::read(&a.path).unwrap(), fs::read(&b.path).unwrap());
    assert!(Command::new(a.path).status().unwrap().success());
    fs::remove_dir_all(root).unwrap();
}
