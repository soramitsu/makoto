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
    assert!(!compile.iter().any(|flag| flag == "-mno-outline-atomics"));
    let services = args(&platform.compile_for(true));
    assert_eq!(
        services.iter().any(|flag| flag == "-mno-outline-atomics"),
        target == Target::Arm64LinuxMusl
    );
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

#[cfg(all(
    target_os = "linux",
    any(target_arch = "aarch64", target_arch = "x86_64")
))]
#[test]
#[cfg_attr(
    not(feature = "linux-recipe-tests"),
    ignore = "requires the Linux release toolchain"
)]
fn configured_linux_recipe_rebuilds_the_exact_emitted_static_executable() {
    let target = Target::native().unwrap();
    let recipe = super::super::Recipe::for_target(target).unwrap();
    let fixture = crate::emission_tests::program(
        r#"
        fn main() -> u8 uses io {
            print_str("bounded image");
            println();
            7
        }
    "#,
    );
    let source = crate::emit_c(&fixture, crate::Mode::Release).unwrap();
    let first = Stage::new(&std::env::temp_dir()).unwrap();
    let second = Stage::new(&std::env::temp_dir()).unwrap();
    let rebuilt = super::super::Recipe::for_target(target).unwrap();
    assert_eq!(recipe.target(), target);
    assert_eq!(recipe.digest(), rebuilt.digest());
    let a = super::super::build(&source, &recipe, &first.0).unwrap();
    let b = super::super::build(&source, &rebuilt, &second.0).unwrap();
    let content = fs::read(&a.path).unwrap();
    let machine = Platform::select(target).unwrap().machine;
    elf::inspect(&content, machine).unwrap();
    assert_eq!(content, fs::read(b.path).unwrap());
    assert_eq!(a.digest, b.digest);
    assert_eq!(a.digest, digest(DigestKind::Artifact, &content));
    assert_eq!(a.generated_c, super::super::generated_c_digest(&source));
    let output = Command::new(&a.path).env_clear().output().unwrap();
    assert_eq!(output.status.code(), Some(7));
    assert_eq!(output.stdout, b"bounded image\n");
    assert!(output.stderr.is_empty());
}

#[cfg(all(
    target_os = "linux",
    any(target_arch = "aarch64", target_arch = "x86_64")
))]
#[test]
#[cfg_attr(
    not(feature = "linux-recipe-tests"),
    ignore = "requires the Linux release toolchain"
)]
fn configured_linux_recipe_checks_measured_bytes_before_limiting_object_imports() {
    let target = Target::native().unwrap();
    let (mut recipe, tools, _) = measure(target).unwrap();
    let stage = Stage::new(&std::env::temp_dir()).unwrap();
    let output = stage.0.join("out");
    let refusal = |input: &str, recipe: &LinuxRecipe, code, message| {
        let err = build(input, recipe, &tools, &output).unwrap_err();
        assert!(
            err.iter()
                .any(|d| d.code == code && d.message.contains(message)),
            "{err:?}"
        );
        assert!(fs::read_dir(&output).unwrap().next().is_none());
    };
    refusal(
        "#include <stdio.h>\nint main(void) { return fopen(\"unused\", \"r\") != 0; }",
        &recipe,
        CLOSURE,
        "unsupported external symbol",
    );
    refusal(
        "int main(void) { return; }",
        &recipe,
        BUILD,
        "Clang did not compile the generated C for Linux",
    );
    let filename = stage.0.join("replaced-header.h");
    fs::write(&filename, b"changed after selection").unwrap();
    recipe.headers.values_mut().next().unwrap().path = filename.clone();
    refusal(
        "int main(void) { return 0; }",
        &recipe,
        BUILD,
        "native input changed",
    );
    let (mut recipe, _, _) = measure(target).unwrap();
    let input = recipe.link_inputs.get_mut(Path::new("crt1.o")).unwrap();
    input.digest = file_digest(&filename).unwrap();
    input.path = filename;
    refusal(
        "int main(void) { return 0; }",
        &recipe,
        BUILD,
        "not a regular archive or a relocatable ELF object",
    );
}
