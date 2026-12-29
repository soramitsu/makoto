use super::*;

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
#[test]
#[ignore = "requires Apple clang in /Applications/Xcode.app"]
fn clang_resource_probe_preserves_the_selected_xcode_symlink() {
    let stage = Stage::new(&std::env::temp_dir()).unwrap();
    let selected = stage.0.join("Xcode.app");
    std::os::unix::fs::symlink("/Applications/Xcode.app", &selected).unwrap();
    let toolchain = selected.join("Contents/Developer").join(TOOLCHAIN);
    let clang = || {
        let mut cmd = Command::new(toolchain.join("bin/clang"));
        cmd.env_clear().envs(ENVIRONMENT.iter().copied());
        cmd
    };
    let parent = toolchain.join("lib/clang");
    let resource = probe_resource_dir(clang(), &parent).unwrap();
    assert_eq!(resource.parent(), Some(parent.as_path()));
    assert_eq!(
        resource.canonicalize().unwrap(),
        resource_dir().unwrap().canonicalize().unwrap()
    );
    assert!(probe_resource_dir(clang(), &stage.0.join("other")).is_err());
}

#[test]
fn compiler_inventory_uses_one_depfile_rule_and_paths_inside_measured_roots() {
    let resource = Path::new("/toolchain/lib/clang/20");
    let builtin = "/toolchain/lib/clang/20/include/stddef.h";
    let relative = "usr/include/sys/types.h";
    let system = sdk().join(relative);
    assert_eq!(
        header_paths(b"program.o: program.c /toolchain/lib/clang/20/include/stddef.h \\\n  /sdk/usr/include/sys/types.h\n").unwrap(),
        [PathBuf::from("program.c"), PathBuf::from(builtin), PathBuf::from("/sdk/usr/include/sys/types.h")],
    );
    assert_eq!(
        logical_name(Path::new(builtin), resource).unwrap(),
        "resource/include/stddef.h"
    );
    assert_eq!(
        logical_name(&system, resource).unwrap(),
        format!("sdk/{relative}")
    );
    for path in [
        resource.join("include/../types.h"),
        PathBuf::from("/other/include/stddef.h"),
    ] {
        let error = logical_name(&path, resource).unwrap_err();
        assert!(error.iter().any(|d| d.code == ENV), "{path:?}: {error:?}");
    }
    for bad in [
        b"another.o: program.c".as_slice(),
        b"program.o: program.c\nother.o: other.c",
        b"program.o: a\\ b.h",
        b"program.o: a.h # secondary",
        b"program.o: a$tag.h",
        b"program.o: \xff",
    ] {
        let error = header_paths(bad).unwrap_err();
        assert!(
            error
                .iter()
                .any(|d| d.code == BUILD && d.message.contains("inventory"))
        );
    }
}

#[test]
fn publication_names_exact_bytes_and_leaves_no_temporary_output_on_failure() {
    let parent = Stage::new(&std::env::temp_dir()).unwrap();
    let first = Stage::new(&parent.0).unwrap();
    let missing = publish(&first, &parent.0, "int main(void) {}").unwrap_err();
    assert!(
        missing
            .iter()
            .any(|d| d.code == IO && d.message.contains("read generated artifact"))
    );
    assert_eq!(fs::read_dir(&parent.0).unwrap().count(), 1);

    let exact = b"deterministic native artifact";
    let source = "int main(void) { return 0; }";
    fs::write(first.0.join("program"), exact).unwrap();
    let artifact = publish(&first, &parent.0, source).unwrap();
    assert_eq!(artifact.size, exact.len() as u64);
    assert_eq!(artifact.digest, digest(DigestKind::Artifact, exact));
    assert_eq!(artifact.generated_c, generated_c_digest(source));
    assert_eq!(fs::read(&artifact.path).unwrap(), exact);
    assert!(!first.0.join("program").exists());
    let staging_path = first.0.clone();
    drop(first);
    assert!(!staging_path.exists());
    assert_eq!(fs::read_dir(&parent.0).unwrap().count(), 1);

    let second = Stage::new(&parent.0).unwrap();
    fs::write(second.0.join("program"), b"another artifact").unwrap();
    let invalid_directory = parent.0.join("missing");
    let refused = publish(&second, &invalid_directory, source).unwrap_err();
    assert!(
        refused
            .iter()
            .any(|d| d.code == IO && d.message.contains("publish generated artifact"))
    );
    assert_eq!(fs::read(&artifact.path).unwrap(), exact);
    assert!(!invalid_directory.exists());
}
