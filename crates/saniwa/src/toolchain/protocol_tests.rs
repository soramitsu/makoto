use super::*;

#[test]
fn installed_tool_identity_follows_relative_paths_and_file_bytes() {
    let tmp = Scratch::new(&std::env::temp_dir()).unwrap();
    let build = |name: &str| {
        let root = tmp.path().join(name);
        for dir in ["bin", "include", "lib/lean", "share"] {
            fs::create_dir_all(root.join(dir)).unwrap();
        }
        fs::write(root.join("bin/lean"), b"program").unwrap();
        fs::write(root.join("lib/lean/module.olean"), b"module").unwrap();
        root
    };
    let a = build("one");
    let b = build("two");
    let original = kernel_inventory(&a).unwrap();
    assert_eq!(kernel_inventory(&b).unwrap(), original);
    fs::write(b.join("unrelated"), b"ignored").unwrap();
    assert_eq!(kernel_inventory(&b).unwrap(), original);
    let module = b.join("lib/lean/module.olean");
    fs::write(&module, b"edited").unwrap();
    assert_ne!(kernel_inventory(&b).unwrap(), original);
    fs::write(&module, b"module").unwrap();
    fs::rename(module, b.join("lib/lean/other.olean")).unwrap();
    assert_ne!(kernel_inventory(&b).unwrap(), original);
    assert_ne!(
        tree_digest(&a.join("lib")).unwrap(),
        tree_digest(&b.join("lib")).unwrap()
    );
}

#[test]
fn relinking_preserves_the_old_program_and_corrupt_snapshots_are_refused() {
    let tmp = Scratch::new(&std::env::temp_dir()).unwrap();
    let build = tmp.path();
    fs::create_dir_all(build.join("build/bin")).unwrap();
    let source = build.join("build/bin/replay");
    fs::write(&source, b"first").unwrap();
    let first = freeze_program(build, "replay").unwrap();
    assert_eq!(first.1, digest(DigestKind::Tool, b"first"));
    assert_eq!(freeze_program(build, "replay").unwrap(), first);
    fs::write(&source, b"second").unwrap();
    let second = freeze_program(build, "replay").unwrap();
    assert_ne!(second.0, first.0);
    assert_eq!(fs::read(first.0).unwrap(), b"first");
    fs::write(&second.0, b"foreign").unwrap();
    assert_eq!(freeze_program(build, "replay").unwrap_err().code, "W0011");
    assert_eq!(fs::read(second.0).unwrap(), b"foreign");
}

#[cfg(unix)]
#[test]
fn inventories_follow_only_contained_file_links_and_keep_their_names() {
    use std::os::unix::fs::symlink;
    let dir = Scratch::new(&std::env::temp_dir()).unwrap();
    let root = dir.path().join("library");
    fs::create_dir(&root).unwrap();
    let target = root.join("module");
    let alias = root.join("alias");
    fs::write(&target, b"module").unwrap();
    fs::write(&alias, b"module").unwrap();
    let original = tree_digest(&root).unwrap();
    fs::remove_file(&alias).unwrap();
    symlink("module", &alias).unwrap();
    assert_eq!(tree_digest(&root).unwrap(), original);
    fs::remove_file(&alias).unwrap();
    let outside = dir.path().join("outside");
    fs::write(&outside, b"module").unwrap();
    symlink(outside, &alias).unwrap();
    assert_eq!(tree_digest(&root).unwrap_err().code, "W0011");
    fs::remove_file(&alias).unwrap();
    symlink(&root, &alias).unwrap();
    assert_eq!(tree_digest(&root).unwrap_err().code, "W0011");
}

#[cfg(unix)]
#[test]
fn frozen_programs_require_regular_files_and_match_every_chunk() {
    use std::os::unix::fs::symlink;
    let dir = Scratch::new(&std::env::temp_dir()).unwrap();
    let build = dir.path();
    fs::create_dir_all(build.join("build/bin")).unwrap();
    let source = build.join("build/bin/worker");
    let mut bytes = vec![42; 256 * 1024 + 17];
    fs::write(&source, &bytes).unwrap();
    let (dest, _) = freeze_program(build, "worker").unwrap();
    assert_eq!(freeze_program(build, "worker").unwrap().0, dest);
    *bytes.last_mut().unwrap() = 43;
    fs::write(&dest, bytes).unwrap();
    assert_eq!(freeze_program(build, "worker").unwrap_err().code, "W0011");
    fs::remove_file(&dest).unwrap();
    symlink(&source, &dest).unwrap();
    assert_eq!(freeze_program(build, "worker").unwrap_err().code, "W0011");
    let link = build.join("build/bin/alias");
    symlink(source, link).unwrap();
    assert!(freeze_program(build, "alias").is_err());
}

#[cfg(unix)]
impl Toolchain {
    /// Private directories for testing the Rust worker protocol. No installed
    /// tool or receipt directory is shared with a real verifier.
    pub(crate) fn protocol_fixture(root: &Path) -> Self {
        let support = root.join("support");
        let producer = root.join("producer");
        let lib = root.join("lib");
        for directory in [&support, &producer, &lib] {
            fs::create_dir(directory).unwrap();
        }
        Self {
            root: root.into(),
            lib,
            support_files: tree_digest(&support).unwrap(),
            producer_files: tree_digest(&producer).unwrap(),
            support,
            producer,
            replay: root.join("replay"),
            frontend: root.join("frontend"),
            exporter: root.join("exporter"),
            lean: root.join("lean"),
            kernel: digest(DigestKind::Tool, b"fixture kernel"),
            builder: digest(DigestKind::Tool, b"fixture builder"),
            base_receipts: root.join("receipts"),
        }
    }
}
