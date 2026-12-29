use super::super::*;
use super::*;
use crate::host_libraries::compiled_units;
use crate::HostPrefixes;
use makoto_core::HostOp;

fn tls() -> HostNeeds {
    HostNeeds::of(HostOp::TlsVerified)
}

fn crypto() -> HostNeeds {
    HostNeeds::of(HostOp::ChachaSeal)
}

fn bls() -> HostNeeds {
    HostNeeds::of(HostOp::BlsSign)
}

fn write(root: &Path, path: &str, bytes: &[u8]) {
    let path = root.join(path);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, bytes).unwrap();
}

fn relock(root: &Path, target: Target) {
    fs::write(root.join(LOCK), inventory(target, &files(root).unwrap()).unwrap()).unwrap();
}

/// A provider directory for `target` with a correct lock over stand-in files. It shows
/// what a lock is worth: these bytes never came from an OpenSSL source.
pub(in crate::recipe) fn directory(name: &str, target: Target, crypto: &[u8]) -> PathBuf {
    let root = std::env::temp_dir().join(format!("makoto-unix-provider-{}-{name}", std::process::id()));
    let _ = fs::remove_dir_all(&root);
    for header in ["crypto.h", "evp.h", "ssl.h"] {
        write(&root, &format!("include/openssl/{header}"), header.as_bytes());
    }
    write(&root, "lib/libcrypto.a", &[&b"!<arch>\n"[..], crypto].concat());
    write(&root, "lib/libssl.a", b"!<arch>\nssl");
    write(&root, LOCK, b"");
    relock(&root, target);
    root
}

/// The qualification list that names the provider in `root`, as this compiler would after
/// a reviewed build. Only tests can pass a list other than the embedded one.
pub(in crate::recipe) fn naming(root: &Path, target: Target) -> String {
    format!("# a comment\n{} {}\n", target.name(), digest(DigestKind::Tool, &fs::read(root.join(LOCK)).unwrap()))
}

pub(in crate::recipe) fn measured(root: &Path, target: Target, list: &str, needs: HostNeeds) -> HostLibraries {
    HostLibraries::none()
        .with_measured_provider(|| measure_at(root, target, list))
        .and_then(|libraries| libraries.with_stand_in_inventory(needs, b"headers"))
        .unwrap()
        .restricted(needs)
        .unwrap()
}

fn refusal<T>(result: Result<T, Diagnostics>) -> String {
    match result {
        Ok(_) => panic!("accepted"),
        Err(d) => d.iter().map(|d| format!("{} {}\n", d.code, d.message)).collect(),
    }
}

fn darwin() -> Recipe {
    let value = |text: &str| digest(DigestKind::Tool, text.as_bytes());
    let tool = |text: &str| ToolIdentity { version: text.to_owned(), digest: value(text) };
    let tools = ToolIdentities { cc: tool("cc"), linker: tool("ld"), sdk: tool("sdk"), inspector: value("dyld_info") };
    Recipe {
        target: Target::Arm64AppleMacos,
        digest: value("base"),
        platform: PlatformRecipe::Darwin(DarwinRecipe {
            tools,
            resource: PathBuf::from("/resource"),
            tool_libraries: BTreeMap::new(),
            inputs: BTreeMap::new(),
            runtime: None,
        }),
    }
}

#[test]
fn a_lock_names_the_target_the_pinned_source_the_options_and_every_file() {
    for target in TARGETS {
        let root = directory(&format!("lock-{}", target.name()), target, b"one");
        let (library, provider) = measure_at(&root, target, QUALIFIED).unwrap();
        assert_eq!((provider.target, provider.qualified), (target, false));
        assert_eq!(library.libraries.keys().collect::<Vec<_>>(), ["lib/libcrypto.a", "lib/libssl.a"]);
        assert_eq!(library.header_files.len(), 3);
        let lock = fs::read_to_string(root.join(LOCK)).unwrap();
        assert_eq!(provider.lock, digest(DigestKind::Tool, lock.as_bytes()));
        let (version, sha256) = openssl_pin().unwrap();
        assert_eq!((version, sha256.len()), ("3.5.10", 64));
        for part in [SCHEMA, target.name(), version, sha256, "no-shared", "--openssldir=/etc/ssl", "include/openssl/evp.h", "lib/libssl.a"] {
            assert!(lock.contains(&format!("\"{part}\"")), "{part}: {lock}");
        }
        // The directory is not part of the lock, so the same bytes elsewhere are the same provider.
        assert!(!lock.contains(root.to_str().unwrap()));
        fs::remove_dir_all(root).unwrap();
    }
}

#[test]
fn an_absent_provider_and_one_for_another_target_have_their_own_code() {
    assert!(refusal(measure_native(Path::new("/nonexistent/makoto-provider"))).starts_with(NO_HOST_RUNTIME));
    for target in TARGETS {
        for other in TARGETS.into_iter().filter(|other| *other != target) {
            let root = directory(&format!("foreign-{}-{}", target.name(), other.name()), other, b"one");
            let refused = refusal(measure_at(&root, target, &naming(&root, target)));
            assert!(refused.starts_with(NO_HOST_RUNTIME) && refused.contains(other.name()), "{refused}");
            fs::remove_dir_all(root).unwrap();
        }
        // A recipe for a system other than this host is refused before any provider is read.
        if Target::native() != Some(target) {
            assert!(refusal(Recipe::for_target(target).map(|_| ())).starts_with(ENV));
        }
    }
}

#[test]
fn a_directory_that_differs_from_its_lock_is_refused() {
    let target = Target::Arm64AppleMacos;
    let refused = |name: &str, change: &dyn Fn(&Path)| {
        let root = directory(&format!("changed-{name}"), target, b"one");
        let list = naming(&root, target);
        assert!(measure_at(&root, target, &list).unwrap().1.qualified);
        change(&root);
        let refused = refusal(measure_at(&root, target, &list));
        assert!(refused.starts_with(BUILD), "{name}: {refused}");
        fs::remove_dir_all(root).unwrap();
        refused
    };
    let lock = |root: &Path| fs::read_to_string(root.join(LOCK)).unwrap();
    assert!(refused("archive", &|root| write(root, "lib/libcrypto.a", b"!<arch>\ntwo")).contains("differs from"));
    assert!(refused("header", &|root| write(root, "include/openssl/evp.h", b"other")).contains("differs from"));
    assert!(refused("new header", &|root| write(root, "include/openssl/new.h", b"new")).contains("differs from"));
    refused("source", &|root| write(root, LOCK, lock(root).replace("3.5.10", "3.5.11").as_bytes()));
    refused("option", &|root| write(root, LOCK, lock(root).replace("no-dso", "no-xso").as_bytes()));
    refused("layout", &|root| write(root, LOCK, format!("{}\n", lock(root)).as_bytes()));
    assert!(refused("no header", &|root| fs::remove_file(root.join("include/openssl/ssl.h")).unwrap()).contains("lacks"));
    assert!(refused("no archive", &|root| fs::remove_file(root.join("lib/libssl.a")).unwrap()).contains("lacks lib/libssl.a"));
    assert!(refused("no lock", &|root| fs::remove_file(root.join(LOCK)).unwrap()).contains("lacks"));
    assert!(refused("dynamic library", &|root| write(root, "lib/libcrypto.a", b"\xcf\xfa\xed\xfe")).contains("not a static archive"));
    // Files outside the list are refused, whether or not something would read them.
    for extra in ["lib/libblst.a", "lib/libcrypto.dylib", "bin/openssl", "include/other.h", "include/openssl/sub/a.h", "include/openssl/.a.h", "include/openssl/a.inc"] {
        assert!(refused("extra", &|root| write(root, extra, b"!<arch>\n")).contains("not one of its files"), "{extra}");
    }
    #[cfg(unix)]
    assert!(refused("link", &|root| {
        fs::remove_file(root.join("lib/libssl.a")).unwrap();
        std::os::unix::fs::symlink("libcrypto.a", root.join("lib/libssl.a")).unwrap();
    })
    .contains("not one of its files"));
}

/// The lock of a substitute is correct. What stops it is the list in the compiler.
#[test]
fn a_correct_lock_over_other_bytes_is_not_a_release_provider() {
    let target = Target::Arm64AppleMacos;
    let root = directory("substitute", target, b"one");
    let list = naming(&root, target);
    let recipe = darwin().with_services_runtime(measured(&root, target, &list, tls())).unwrap();
    assert_eq!(recipe.id(), UNIX_CRYPTO_RECIPE_ID);

    write(&root, "lib/libcrypto.a", b"!<arch>\nsubstitute");
    relock(&root, target);
    let substitute = measured(&root, target, &list, tls());
    assert!(!substitute.unix_provider().unwrap().qualified);
    let refused = refusal(darwin().with_services_runtime(substitute.clone()));
    assert!(refused.starts_with(BUILD) && refused.contains("not one this compiler names for releases"), "{refused}");
    assert!(refused.contains(&substitute.unix_provider_lock().unwrap().to_string()), "{refused}");
    // The entry counts for its own target and its own digest only.
    write(&root, "lib/libcrypto.a", b"!<arch>\none");
    relock(&root, target);
    assert!(measure_at(&root, target, &list).unwrap().1.qualified);
    for other in [
        list.replace(target.name(), Target::Arm64LinuxMusl.name()),
        list.replace("arm64-apple", "# arm64-apple"),
        list.trim_end().trim_end_matches(|c: char| c.is_ascii_hexdigit()).to_owned(),
        String::new(),
    ] {
        assert!(!measure_at(&root, target, &other).unwrap().1.qualified, "{other}");
    }
    fs::remove_dir_all(root).unwrap();
}

/// Each refusal of the `/2` recipe stays, with its code, for everything but the provider.
#[test]
fn a_macos_release_links_the_provider_or_nothing() {
    let target = Target::Arm64AppleMacos;
    let root = directory("release", target, b"one");
    let list = naming(&root, target);
    let refused = |libraries: HostLibraries| {
        let refused = refusal(darwin().with_services_runtime(libraries));
        assert!(refused.starts_with(BUILD) && refused.contains("without installed libraries"), "{refused}");
    };
    // The installed OpenSSL of a checked build, even with the very bytes of the provider.
    let installed = HostPrefixes { openssl: vec![root.clone()], blst: Vec::new() };
    for needs in [tls(), crypto(), tls().with(crypto())] {
        let installed = HostLibraries::measure(needs, &installed).unwrap().with_stand_in_inventory(needs, b"headers").unwrap();
        assert_eq!(installed.unix_provider_lock(), None);
        refused(installed);
        darwin().with_services_runtime(measured(&root, target, &list, needs)).unwrap();
    }
    // Nothing at all, and BLS signing beside the provider.
    refused(HostLibraries::none());
    let blst = root.with_extension("blst");
    for file in ["include/blst.h", "include/blst_aux.h", "lib/libblst.a"] {
        write(&blst, file, b"!<arch>\n");
    }
    let signing = HostLibraries::none()
        .with_measured_provider(|| measure_at(&root, target, &list))
        .and_then(|libraries| libraries.extended(bls(), &HostPrefixes { openssl: Vec::new(), blst: vec![blst.clone()] }))
        .and_then(|libraries| libraries.with_stand_in_inventory(bls(), b"headers"))
        .unwrap();
    refused(signing.restricted(bls()).unwrap());
    refused(signing);
    // The provider never joins a measurement that holds an installed library.
    let mixed = HostLibraries::measure(tls(), &installed).unwrap().with_measured_provider(|| panic!("measured"));
    assert!(refusal(mixed).starts_with(BUILD));
    // A provider for another target, and a second runtime.
    let foreign = directory("release-foreign", Target::Arm64LinuxMusl, b"one");
    refused(measured(&foreign, Target::Arm64LinuxMusl, &naming(&foreign, Target::Arm64LinuxMusl), tls()));
    let extended = darwin().with_services_runtime(measured(&root, target, &list, tls())).unwrap();
    assert!(refusal(extended.with_services_runtime(measured(&root, target, &list, tls()))).starts_with(BUILD));
    for root in [root, blst, foreign] {
        fs::remove_dir_all(root).unwrap();
    }
}

/// The macOS `/2` record as the compiler computed it before `/3` existed, copied from it.
fn recipe_2(base: Digest, libraries: &HostLibraries) -> Digest {
    let headers = libraries.runtime_headers().unwrap();
    let units = compiled_units(libraries.needs());
    let mut record = from_canonical("{}").unwrap();
    record["id"] = SERVICES_RECIPE_ID.into();
    record["base"] = base.to_string().into();
    record["headers"] = headers.to_string().into();
    record["components"] = libraries.runtime_components().into_iter()
        .map(|(name, value)| vec![name.to_string(), value.to_string()]).collect::<Vec<_>>().into();
    record["program"] = CC_ARGS.iter().chain(&["-fstack-check"]).chain(COMPILE).copied().collect::<Vec<_>>().into();
    record["units"] = units.iter().map(|unit| {
        let mut args: Vec<String> = CC_ARGS.iter().chain(RUNTIME_CC).chain(UNIT_CC).map(|s| s.to_string()).collect();
        args.extend([unit.source.into(), "-o".into(), format!("../{}", unit.object)]);
        args
    }).collect::<Vec<_>>().into();
    let mut link = HOST_LINK.to_vec();
    link.extend(["-fatal_warnings", "program.o"]);
    link.extend(units.iter().map(|unit| unit.object));
    link.push("{sdk}/usr/lib/libSystem.tbd");
    record["link"] = link.into();
    record["imports"] = RUNTIME_IMPORTS.to_vec().into();
    digest(DigestKind::Recipe, to_canonical(&record).unwrap().as_bytes())
}

#[test]
fn a_program_without_tls_keeps_recipe_2_whether_or_not_a_provider_was_measured() {
    let target = Target::Arm64AppleMacos;
    let needs = HostNeeds::thread();
    let plain = HostLibraries::measure(needs, &HostPrefixes { openssl: Vec::new(), blst: Vec::new() })
        .and_then(|libraries| libraries.with_stand_in_inventory(needs, b"headers"))
        .unwrap();
    let recipe = darwin().with_services_runtime(plain.clone()).unwrap();
    assert_eq!(recipe.id(), SERVICES_RECIPE_ID);
    assert_eq!(recipe.digest(), recipe_2(darwin().digest(), &plain));
    assert!(plain.linked_archives().is_empty() && plain.unix_provider_lock().is_none());
    // A process that measured a provider for another program builds this one the same way.
    let root = directory("plain", target, b"one");
    let after = measured(&root, target, "", tls().with(needs)).restricted(needs).unwrap();
    let inventoried = HostLibraries::none()
        .with_measured_provider(|| measure_at(&root, target, ""))
        .and_then(|libraries| libraries.with_stand_in_inventory(needs, b"headers"))
        .unwrap()
        .restricted(needs)
        .unwrap();
    assert_eq!(after.unix_provider_lock(), None);
    assert_eq!(inventoried, plain);
    assert_eq!(darwin().with_services_runtime(inventoried).unwrap().digest(), recipe.digest());
    fs::remove_dir_all(root).unwrap();
}

#[test]
fn recipe_3_binds_the_provider_and_names_it_as_one_component() {
    let target = Target::Arm64AppleMacos;
    let (one, two) = (directory("bind-one", target, b"one"), directory("bind-two", target, b"two"));
    let list = naming(&one, target) + &naming(&two, target);
    let recipe = |root: &Path, needs| darwin().with_services_runtime(measured(root, target, &list, needs)).unwrap();
    let first = recipe(&one, tls());
    assert_eq!(first.digest(), recipe(&one, tls()).digest());
    assert_ne!(first.digest(), recipe(&two, tls()).digest());
    assert_ne!(first.digest(), recipe(&one, crypto()).digest());
    let libraries = measured(&one, target, &list, tls());
    assert_ne!(first.digest(), recipe_2(darwin().digest(), &libraries));
    let components = libraries.runtime_components();
    assert!(components.is_sorted_by(|a, b| a.0 < b.0), "{components:?}");
    assert!(components.contains(&(ID, libraries.unix_provider_lock().unwrap())) && components.iter().all(|(id, _)| *id != "openssl"));
    // `libssl` is linked with TLS only and before the `libcrypto` it calls.
    let archives = |needs| measured(&one, target, &list, needs).linked_archives();
    assert_eq!(archives(tls()), ["host-libs/openssl/lib/libssl.a", "host-libs/openssl/lib/libcrypto.a"].map(PathBuf::from));
    assert_eq!(archives(crypto()), ["host-libs/openssl/lib/libcrypto.a"].map(PathBuf::from));
    for root in [one, two] {
        fs::remove_dir_all(root).unwrap();
    }
}

/// The last check before the linker runs: a release links the archives of its recipe.
#[test]
fn a_release_link_takes_exactly_the_archives_of_its_recipe() {
    let target = Target::Arm64AppleMacos;
    let root = directory("link", target, b"one");
    let list = naming(&root, target);
    let needs = HostNeeds::thread();
    let plain = HostLibraries::measure(needs, &HostPrefixes { openssl: Vec::new(), blst: Vec::new() })
        .and_then(|libraries| libraries.with_stand_in_inventory(needs, b"headers"))
        .unwrap();
    let provided = measured(&root, target, &list, tls());
    let (ssl, crypto) = (PathBuf::from("host-libs/openssl/lib/libssl.a"), PathBuf::from("host-libs/openssl/lib/libcrypto.a"));
    let stage = Stage::new(&std::env::temp_dir()).unwrap();
    for (libraries, archives) in [
        (&plain, vec![crypto.clone()]),
        (&plain, vec![ssl.clone(), crypto.clone()]),
        (&provided, vec![]),
        (&provided, vec![crypto.clone()]),
        (&provided, vec![crypto.clone(), ssl.clone()]),
        (&provided, vec![ssl.clone(), crypto.clone(), PathBuf::from("host-libs/blst/lib/libblst.a")]),
        (&provided, vec![ssl.clone(), PathBuf::from("/opt/homebrew/opt/openssl@3/lib/libcrypto.a")]),
    ] {
        let recipe = darwin().with_services_runtime(libraries.clone()).unwrap();
        let refused = refusal(link_host(&stage, &[], &archives, recipe.darwin().unwrap(), None));
        assert!(refused.starts_with(BUILD) && refused.contains("unexpected link input in a services release"), "{archives:?}: {refused}");
    }
    assert_eq!(release_archives(&plain), Vec::<PathBuf>::new());
    assert_eq!(release_archives(&provided), [ssl, crypto]);
    assert_eq!(release_imports(&plain), RUNTIME_IMPORTS);
    fs::remove_dir_all(root).unwrap();
}

#[test]
fn a_certificate_names_only_a_provider_of_releases() {
    let Some(target) = Target::native().filter(|target| TARGETS.contains(target)) else { return };
    let root = directory("components", target, b"one");
    let list = naming(&root, target);
    let named = measured(&root, target, &list, tls());
    assert_eq!(named.provider_release_components().unwrap(), named.runtime_components());
    assert!(refusal(measured(&root, target, "", tls()).provider_release_components()).contains("not one this compiler names"));
    assert!(refusal(HostLibraries::none().provider_release_components()).starts_with(BUILD));
    fs::remove_dir_all(root).unwrap();
}

/// The names `macos-provider-imports.txt` must hold, measured on a built provider with the
/// compile, link and inspection of the recipe itself. The program refers to every function
/// of the runtime but BLS signing, so no program of the recipe links more. The provider is
/// named for releases in this test alone.
#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
#[test]
#[ignore = "requires a built provider in MAKOTO_UNIX_CRYPTO"]
fn the_import_list_is_what_the_whole_runtime_links() {
    let target = Target::Arm64AppleMacos;
    let root = std::env::var_os(VARIABLE).expect("MAKOTO_UNIX_CRYPTO names no provider");
    let root = fs::canonicalize(root).unwrap();
    let list = naming(&root, target);
    let needs = tls().with(crypto());
    let base = Recipe::for_target(target).unwrap();
    let libraries = HostLibraries::none()
        .with_measured_provider(|| measure_at(&root, target, &list))
        .and_then(|libraries| libraries.inventoried(needs, &base))
        .unwrap()
        .restricted(needs)
        .unwrap();
    println!("provider {}", libraries.unix_provider_lock().unwrap());
    let recipe = base.with_services_runtime(libraries).unwrap();
    let darwin = recipe.darwin().unwrap();
    let runtime = darwin.runtime.as_deref().unwrap();

    let declared = include_str!("../../rt_abi.h").lines().filter_map(|line| {
        let (kind, name) = line.split_once('(')?.0.split_once(' ')?;
        let name = name.trim_start_matches('*');
        (matches!(kind, "void" | "uint64_t" | "int64_t" | "uint32_t") && name.starts_with("mk_") && name != "mk_os_bls_sign").then_some(name)
    });
    let names: Vec<_> = declared.collect();
    assert!(names.contains(&"mk_os_tls_verified") && names.contains(&"mk_os_argon2id"));
    let externs: String = names.iter().map(|name| format!("extern void {name}(void);\n")).collect();
    let source = format!(
        "{externs}static void (*const volatile all[])(void) = {{{}}};\nint main(int argc, char **argv) {{ (void)argv; return all[(unsigned)argc % {}u] == 0; }}\n",
        names.join(", "),
        names.len()
    );
    let stage = Stage::new(&std::env::temp_dir()).unwrap();
    let units = compiled_units(needs);
    runtime.stage_archives(needs, &stage.0).unwrap();
    compile_program(&stage, &source, darwin, true).unwrap();
    for unit in &units {
        compile_unit(&stage, unit, darwin, runtime, runtime.unit_headers(unit).unwrap(), None).unwrap();
    }
    let objects: Vec<_> = units.iter().map(|unit| unit.object).collect();
    let linked = link_host(&stage, &objects, &runtime.linked_archives(), darwin, None);
    assert!(stage.0.join("program").is_file(), "the provider does not link: {linked:?}");
    let report = run(command("dyld_info").args(INSPECT), &stage.0, CLOSURE, "could not inspect the imports").unwrap();
    let report = String::from_utf8(report).unwrap();
    let found: BTreeSet<_> = report
        .lines()
        .filter_map(|line| {
            let mut fields = line.split_ascii_whitespace();
            fields.next()?.strip_prefix("0x")?;
            fields.next()
        })
        .filter(|name| !super::super::IMPORTS.contains(name) && !RUNTIME_IMPORTS.contains(name))
        .collect();
    for name in &found {
        println!("{name}");
    }
    assert_eq!(found.into_iter().collect::<Vec<_>>(), imports(), "macos-provider-imports.txt must hold exactly the names above");
    linked.unwrap();
}

/// An entry of the shipped lists has its one form. That an entry is true is not testable.
#[test]
fn the_embedded_lists_are_well_formed() {
    for line in lines(QUALIFIED) {
        let (target, lock) = line.split_once(' ').unwrap();
        assert!(TARGETS.iter().any(|known| known.name() == target), "{line}");
        let hex = lock.strip_prefix("sha256:").unwrap();
        assert!(hex.len() == 64 && hex.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')), "{line}");
    }
    let names = imports();
    assert!(names.is_sorted_by(|a, b| a < b), "{names:?}");
    for name in &names {
        assert!(name.starts_with('_') && !name.contains(char::is_whitespace), "{name}");
        assert!(!super::super::IMPORTS.contains(name) && !RUNTIME_IMPORTS.contains(name), "{name} is imported already");
        let loader = name.starts_with("_dl") || name.contains("dyld") || name.starts_with("_NS");
        let context = name.contains("context");
        let hardened = name.contains("stack_chk") || name.ends_with("_chk");
        let process = name.starts_with("_exec") || name.starts_with("_posix_spawn") || matches!(*name, "_fork" | "_system" | "_popen");
        assert!(!(loader || context || hardened || process), "{name} means that the provider was built with other options");
    }
    for line in lines(OPTIONS) {
        let (scope, option) = line.split_once(' ').unwrap();
        assert!(scope == "*" || TARGETS.iter().any(|known| known.name() == scope), "{line}");
        assert!(!option.contains(' ') || option.starts_with("env ") || option.starts_with("configure "), "{line}");
    }
    for target in TARGETS {
        let options = options(target);
        assert_eq!(options.iter().filter(|option| option.starts_with("configure ")).count(), 1);
        for required in ["no-shared", "no-module", "no-dso", "no-engine", "no-autoload-config", "no-async", "-fno-stack-protector", "-D_FORTIFY_SOURCE=0"] {
            assert!(options.contains(&required), "{}: {required}", target.name());
        }
    }
}
