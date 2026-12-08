use super::super::Stage;
use super::*;

#[test]
fn each_windows_platform_records_a_distinct_and_matching_pe_abi() {
    for (target, machine, march, link) in [
        (Target::Arm64Windows, pe::ARM64, "armv8-a", "/machine:arm64"),
        (Target::X86_64Windows, pe::X86_64, "x86-64", "/machine:x64"),
    ] {
        let platform = Platform::select(target).unwrap();
        assert_eq!(platform.target, target);
        assert_eq!(
            (platform.machine, platform.march, platform.link_machine),
            (machine, march, link)
        );
    }
    let refused = Platform::select(Target::Arm64AppleMacos).err().unwrap();
    assert!(refused.iter().any(|d| d.code == ENV));
}

#[test]
fn windows_llvm_inventory_includes_local_dlls_and_tracks_their_bytes() {
    let stage = Stage::new(&std::env::temp_dir()).unwrap();
    let clang = stage.0.join("clang.exe");
    fs::write(&clang, b"tool").unwrap();
    let lower = stage.0.join("libclang.dll");
    let upper = stage.0.join("archive.DLL");
    for (path, content) in [
        (&lower, b"clang library".as_slice()),
        (&upper, b"archive library"),
        (&stage.0.join("help.txt"), b"documentation"),
    ] {
        fs::write(path, content).unwrap();
    }
    let dlls = windows_llvm_dlls(clang.to_str().unwrap()).unwrap();
    assert_eq!(dlls, BTreeSet::from([lower.clone(), upper.clone()]));
    assert_ne!(file_digest(&lower).unwrap(), file_digest(&upper).unwrap());
    let old = file_digest(&upper).unwrap();
    fs::write(&upper, b"replaced archive library").unwrap();
    assert_ne!(old, file_digest(&upper).unwrap());
    fs::remove_file(&lower).unwrap();
    assert!(file_digest(&lower).is_err());
}

#[cfg(unix)]
#[test]
fn darwin_cross_tool_inventory_requires_the_tool_and_every_external_dylib() {
    let stage = Stage::new(&std::env::temp_dir()).unwrap();
    let tool = stage.0.join("clang");
    let library = stage.0.join("local library.dylib");
    fs::write(&tool, b"clang executable").unwrap();
    fs::write(&library, b"local library").unwrap();
    let line = |path: &Path| {
        format!(
            "dyld[42]: <00000000-0000-0000-0000-000000000001> {}\n",
            path.display()
        )
    };
    let signed = line(&tool);
    let installed = line(&library);
    let shared_cache = line(Path::new("/usr/lib/libSystem.B.dylib"));
    let report = format!(
        "clang version 21.0.0\n{signed}{installed}{shared_cache}dyld[42]: move loaded to delayed: marker\n"
    );
    assert_eq!(
        dyld_dependencies(tool.to_str().unwrap(), report.as_bytes()).unwrap(),
        BTreeSet::from([library.canonicalize().unwrap()]),
    );
    for malformed in [
        installed,
        format!("{signed}dyld[42]: malformed record\n"),
        format!("{signed}{}", line(Path::new("relative.dylib"))),
        format!("{signed}{}", line(&stage.0.join("missing.dylib"))),
    ] {
        let error = dyld_dependencies(tool.to_str().unwrap(), malformed.as_bytes()).unwrap_err();
        assert!(
            error
                .iter()
                .any(|d| d.code == ENV && d.message.contains("libraries loaded"))
        );
    }
}
