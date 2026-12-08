use super::*;

#[test]
fn linux_stages_only_normal_relative_header_paths_and_rechecks_bytes() {
    let temp = Stage::new(&std::env::temp_dir()).unwrap();
    let filename = temp.0.join("stdint.h");
    fs::write(&filename, "typedef unsigned char uint8_t;\n").unwrap();
    let measured = Input {
        path: filename.clone(),
        digest: file_digest(&filename).unwrap(),
    };
    let name = header_name(MUSL_HEADERS, Path::new("bits/stdint.h")).unwrap();
    assert_eq!(name, Path::new(MUSL_HEADERS).join("bits/stdint.h"));
    assert_eq!(
        records(&BTreeMap::from([(name.clone(), measured.clone())])),
        [[name.display().to_string(), measured.digest.to_string()]],
    );
    assert_eq!(
        verified_bytes(&measured).unwrap(),
        b"typedef unsigned char uint8_t;\n"
    );
    for name in ["", "../stdint.h", "bits/../stdint.h", "/stdint.h"] {
        let error = header_name(MUSL_HEADERS, Path::new(name)).unwrap_err();
        assert!(
            error
                .iter()
                .any(|d| d.code == ENV && d.message.contains("invalid Linux native header name"))
        );
    }
    fs::write(&filename, "typedef unsigned short uint8_t;\n").unwrap();
    let changed = verified_bytes(&measured).unwrap_err();
    assert!(changed.iter().any(|d| d.message.contains("changed after")));
    fs::remove_file(&filename).unwrap();
    assert!(verified_bytes(&measured).is_err());
}

#[test]
fn linux_tool_commands_use_only_staged_includes_and_explicit_static_inputs() {
    let Some(target @ (Target::Arm64LinuxMusl | Target::X86_64LinuxMusl)) = Target::native() else {
        return;
    };
    let platform = Platform::select(target).unwrap();
    let args = |command: &Command| {
        command
            .get_args()
            .map(|arg| arg.to_string_lossy().into_owned())
            .collect::<Vec<_>>()
    };
    let compiler = platform.compile_program();
    assert_eq!(compiler.get_program(), platform.loader);
    let compile = args(&compiler);
    assert_eq!(&compile[..2], ["--inhibit-cache", CLANG]);
    assert!(compile.contains(&"-nostdinc".to_owned()));
    assert!(
        compile
            .windows(2)
            .any(|pair| pair == ["-target", target.name()])
    );
    let include: Vec<_> = compile
        .windows(2)
        .filter(|w| w[0] == "-isystem")
        .map(|w| w[1].as_str())
        .collect();
    assert_eq!(include, [CLANG_HEADERS, MUSL_HEADERS]);
    let ld = args(&platform.linker());
    assert_eq!(&ld[..2], ["--inhibit-cache", LLD]);
    for required in [
        platform.max_page_size,
        "noexecstack",
        "--static",
        "libc.a",
        "program.o",
    ] {
        assert!(ld.contains(&required.to_owned()), "{ld:?}");
    }
    assert!(!ld.iter().any(|input| input.starts_with("-l")));
}
