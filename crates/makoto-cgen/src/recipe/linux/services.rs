//! The static Linux /2 and /3 recipes. In /2 only embedded units can extend the link.
//! /3 adds the headers and archives of the static OpenSSL provider, and nothing else.
//! Header discovery runs before approval. A build stages those exact bytes and
//! compares a fresh dependency list for each translation unit.
use super::*;
use crate::host_libraries::{compiled_units, Unit, UnitHeaders};
use crate::recipe::unix_provider::{self, UnixProvider};
use crate::HostLibraries;
#[cfg(test)]
use crate::HostNeeds;

/// The provider that extends the recipe of `target`, or none for the embedded runtime.
/// Every other set of libraries is refused. A checked build may use a provider that this
/// compiler does not name for releases, so that one can be tried before it is qualified.
fn supported(
    libs: &HostLibraries,
    target: Target,
    release: bool,
) -> Result<Option<&UnixProvider>, Diagnostics> {
    unix_provider::admitted(
        libs,
        target,
        release,
        "the Linux services recipe requires only the embedded host runtime",
    )
}

fn source(dir: &Path, unit: &Unit, libs: &HostLibraries) -> Result<(), Diagnostics> {
    let provided = libs.unix_provider().is_some() && unit.includes == ["openssl"];
    if !provided && (!unit.includes.is_empty() || !unit.defines.is_empty()) {
        return Err(diagnostic(
            BUILD,
            "unexpected installed dependency in the Linux host runtime",
        ));
    }
    fs::create_dir(dir)
        .and_then(|()| fs::write(dir.join(unit.source), unit.text))
        .and_then(|()| {
            unit.headers.iter().try_for_each(|(file, text)| {
                let dest = dir.join(file);
                fs::create_dir_all(dest.parent().unwrap())?;
                fs::write(dest, text)
            })
        })
        .map_err(|_| diagnostic(IO, "could not stage the Linux host runtime"))?;
    libs.stage_headers(unit, dir).map(|_| ())
}

fn paths(report: &[u8], unit: &Unit) -> Result<BTreeSet<PathBuf>, Diagnostics> {
    let mut deps = BTreeSet::new();
    let mut found = false;
    for p in header_paths(report)? {
        let path = p.strip_prefix(".").unwrap_or(&p);
        if path == Path::new(unit.source) {
            found = true;
        } else if !super::super::own_header(path, unit) {
            deps.insert(path.to_owned());
        }
    }
    if !found {
        return Err(diagnostic(
            BUILD,
            "missing source in Linux runtime dependency report",
        ));
    }
    Ok(deps)
}

fn unit_flags(command: &mut Command, unit: &Unit) {
    if unit.source.ends_with(".S") {
        // This one assembly input is the toolchain's own context switch.
        command.arg("-Wno-unused-command-line-argument");
    } else {
        command.arg("-fstack-clash-protection");
        match unit.source {
            "static.c" => {
                command.args(["-I.", "-DNDEBUG", "-DMI_STATIC_LIB", "-fgnu-inline-asm"]);
            }
            "rt_sched.c" => {
                command.args(["-I.", "-DMK_MIMALLOC"]);
            }
            _ => {}
        }
        for define in unit.defines {
            command.arg(format!("-D{define}"));
        }
        for library in unit.includes {
            command
                .arg("-I")
                .arg(format!("host-libs/{library}/include"));
        }
    }
}

pub(in crate::recipe) fn inventory_units(
    units: &[&Unit],
    libs: &HostLibraries,
    linux: &LinuxRecipe,
    tools: &ToolIdentities,
) -> Result<Vec<UnitHeaders>, Diagnostics> {
    supported(libs, linux.platform.target, false)?;
    check_tools(linux, tools)?;
    let resource = resource_dir()?;
    let clang = resource.join("include");
    let musl =
        Path::new("/usr/include").join(format!("{}-linux-musl", linux.platform.architecture));
    let stage = Stage::new(&std::env::temp_dir())?;
    let mut result = Vec::new();
    // Inventory covers all reachable variants, including host.c with and without
    // OpenSSL. Variants share an object name but must never share staged inputs.
    for (index, unit) in units.iter().enumerate() {
        let dir = stage.0.join(format!("unit-{index}"));
        source(&dir, unit, libs)?;
        let mut cc = linux.platform.compiler(&resource, &clang, &musl);
        unit_flags(&mut cc, unit);
        cc.args(["-M", "-MT", "program.o", unit.source]);
        let deps = run(
            &mut cc,
            &dir,
            ENV,
            "could not inventory Linux runtime headers",
        )?;
        let mut inventory = UnitHeaders::default();
        for p in paths(&deps, unit)? {
            if let Some(name) = super::super::staged_header(&p) {
                inventory.staged.insert(name);
                continue;
            }
            let logical = if let Ok(relative) = p.strip_prefix(&clang) {
                header_name(CLANG_HEADERS, relative)?
            } else if let Ok(relative) = p.strip_prefix(&musl) {
                header_name(MUSL_HEADERS, relative)?
            } else {
                return Err(diagnostic(
                    ENV,
                    "a Linux runtime header is outside the measured sysroot",
                ));
            };
            let hash = file_digest(&p)?;
            inventory.files.insert(p, hash);
            inventory
                .logical
                .insert(logical.display().to_string(), hash);
        }
        result.push(inventory);
    }
    Ok(result)
}

fn unit_command(platform: &Platform, unit: &Unit) -> Command {
    let mut cmd = platform.compiler(
        Path::new("."),
        Path::new(CLANG_HEADERS),
        Path::new(MUSL_HEADERS),
    );
    unit_flags(&mut cmd, unit);
    cmd.args(["-MD", "-MF", "compile.d", "-MT", "program.o"]);
    if unit.source.ends_with(".S") {
        // Invoke both stages directly through the measured loader. A multi-job
        // driver can otherwise try to use the loader itself as a Clang binary.
        cmd.args(["-E", "-P", unit.source, "-o", "switch.s"]);
    } else {
        cmd.args(["-c", unit.source, "-o", unit.object]);
    }
    cmd
}

fn assembly(platform: &Platform, unit: &Unit) -> Option<Command> {
    if !unit.source.ends_with(".S") {
        return None;
    }
    let mut cmd = tool_command(platform.loader, CLANG);
    cmd.args([
        "-cc1as",
        "-triple",
        platform.target.name(),
        "-filetype",
        "obj",
        "-o",
        unit.object,
        "switch.s",
    ]);
    Some(cmd)
}

fn arguments(command: Command) -> Vec<String> {
    command
        .get_args()
        .map(|s| s.to_string_lossy().into_owned())
        .collect()
}

pub(in crate::recipe) fn attach_runtime(
    recipe: &mut LinuxRecipe,
    base: Digest,
    libraries: HostLibraries,
    release: bool,
) -> Result<Digest, Diagnostics> {
    if recipe.runtime.is_some() {
        return Err(diagnostic(BUILD, "the Linux recipe already has a runtime"));
    }
    let provider = supported(&libraries, recipe.platform.target, release)?.copied();
    let headers = libraries
        .runtime_headers()
        .ok_or_else(|| diagnostic(BUILD, "missing Linux runtime header inventory"))?;
    let units = compiled_units(libraries.needs());
    let mut identity =
        from_canonical("{}").map_err(|_| diagnostic(ENV, "invalid Linux runtime record"))?;
    identity["id"] = super::super::SERVICES_RECIPE_ID.into();
    identity["base"] = base.to_string().into();
    identity["headers"] = headers.to_string().into();
    identity["components"] = libraries
        .runtime_components()
        .iter()
        .map(|(name, hash)| vec![name.to_string(), hash.to_string()])
        .collect::<Vec<_>>()
        .into();
    identity["program"] = arguments(recipe.platform.compile_for(true)).into();
    identity["runtime"] = units
        .iter()
        .flat_map(|unit| {
            std::iter::once(unit_command(&recipe.platform, unit))
                .chain(assembly(&recipe.platform, unit))
        })
        .map(arguments)
        .collect::<Vec<_>>()
        .into();
    let archives = libraries.linked_archives();
    identity["link"] = arguments(recipe.platform.link_for(&units, &archives)).into();
    if let Some(provider) = provider {
        identity["id"] = super::super::UNIX_CRYPTO_RECIPE_ID.into();
        identity["provider"] = provider.lock.to_string().into();
    }
    let canonical =
        to_canonical(&identity).map_err(|_| diagnostic(ENV, "invalid Linux runtime identity"))?;
    recipe.runtime = Some(Box::new(libraries));
    Ok(digest(DigestKind::Recipe, canonical.as_bytes()))
}

pub(super) fn compile(
    stage: &Path,
    platform: &Platform,
    libraries: &HostLibraries,
) -> Result<Vec<&'static Unit>, Diagnostics> {
    let units = compiled_units(libraries.needs());
    let resource = resource_dir()?.join("include");
    let musl = Path::new("/usr/include").join(format!("{}-linux-musl", platform.architecture));
    for unit in &units {
        let dir = stage.join(unit.source);
        source(&dir, unit, libraries)?;
        let measured = libraries
            .unit_headers(unit)
            .ok_or_else(|| diagnostic(BUILD, "missing measured Linux unit"))?;
        let mut expected = BTreeSet::new();
        for (path, hash) in &measured.files {
            let logical = if let Ok(relative) = path.strip_prefix(&resource) {
                header_name(CLANG_HEADERS, relative)?
            } else if let Ok(relative) = path.strip_prefix(&musl) {
                header_name(MUSL_HEADERS, relative)?
            } else {
                return Err(diagnostic(BUILD, "unrecognized measured Linux header"));
            };
            if measured.logical.get(&logical.display().to_string()) != Some(hash) {
                return Err(diagnostic(BUILD, "Linux runtime header identity changed"));
            }
            let bytes = verified_bytes(&Input {
                path: path.clone(),
                digest: *hash,
            })?;
            let dest = dir.join(&logical);
            fs::create_dir_all(dest.parent().unwrap())
                .and_then(|()| fs::write(dest, bytes))
                .map_err(|_| diagnostic(IO, "could not stage Linux runtime header"))?;
            expected.insert(logical);
        }
        run(
            &mut unit_command(platform, unit),
            &dir,
            BUILD,
            &format!("could not compile {}", unit.name),
        )?;
        let report = fs::read(dir.join("compile.d"))
            .map_err(|_| diagnostic(IO, "missing Linux runtime dependency inventory"))?;
        // The staged copies of provider headers, by the names the inventory recorded.
        expected.extend(measured.staged.iter().map(PathBuf::from));
        if paths(&report, unit)? != expected
            || expected.len() != measured.logical.len() + measured.staged.len()
        {
            return Err(diagnostic(
                BUILD,
                "Linux runtime read a different set of headers",
            ));
        }
        if let Some(mut assembler) = assembly(platform, unit) {
            run(
                &mut assembler,
                &dir,
                BUILD,
                "could not assemble the Linux context switch",
            )?;
        }
        let object = fs::read(dir.join(unit.object))
            .map_err(|_| diagnostic(IO, "missing Linux runtime object"))?;
        if !is_relocatable(&object, platform.machine) {
            return Err(diagnostic(
                CLOSURE,
                "Linux runtime object is for the wrong target",
            ));
        }
        fs::write(stage.join(unit.object), object)
            .map_err(|_| diagnostic(IO, "could not stage Linux runtime object"))?;
    }
    libraries.stage_archives(libraries.needs(), stage)?;
    Ok(units)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn runtime_dependencies_include_the_unit_and_only_external_headers() {
        let unit = compiled_units(HostNeeds::thread())[0];
        let names = paths(
            b"program.o: host.c ./rt_internal.h rt_abi.h musl-include/stdlib.h\n",
            unit,
        )
        .unwrap();
        assert_eq!(
            names,
            BTreeSet::from([PathBuf::from("musl-include/stdlib.h")])
        );
        assert!(paths(b"program.o: other.c rt_abi.h\n", unit).is_err());
        assert!(supported(&HostLibraries::none(), Target::Arm64LinuxMusl, true).is_err());
        assert!(supported(&HostLibraries::none(), Target::Arm64LinuxMusl, false).is_err());
    }

    /// The recipes of both Linux targets, as records: no tool of a Linux host is needed.
    fn recipes() -> [LinuxRecipe; 2] {
        let platform =
            |target, architecture, march, emulation, max_page_size, machine, loader| LinuxRecipe {
                runtime: None,
                platform: Platform {
                    target,
                    architecture,
                    march,
                    emulation,
                    max_page_size,
                    machine,
                    loader,
                },
                headers: BTreeMap::new(),
                link_inputs: BTreeMap::new(),
                compiler_libraries: BTreeSet::new(),
                linker_libraries: BTreeSet::new(),
                tool_libraries: BTreeMap::new(),
            };
        [
            platform(
                Target::Arm64LinuxMusl,
                "aarch64",
                "armv8-a",
                "aarch64linux",
                "max-page-size=65536",
                elf::AARCH64,
                "/lib/ld-linux-aarch64.so.1",
            ),
            platform(
                Target::X86_64LinuxMusl,
                "x86_64",
                "x86-64",
                "elf_x86_64",
                "max-page-size=4096",
                elf::X86_64,
                "/lib64/ld-linux-x86-64.so.2",
            ),
        ]
    }

    fn embedded() -> HostLibraries {
        let none = crate::HostPrefixes {
            openssl: Vec::new(),
            blst: Vec::new(),
        };
        let needs = HostNeeds::thread();
        HostLibraries::measure(needs, &none)
            .and_then(|libraries| libraries.with_stand_in_inventory(needs, b"headers"))
            .unwrap()
    }

    fn refusal<T>(result: Result<T, Diagnostics>) -> String {
        let Err(refused) = result else {
            panic!("accepted")
        };
        let mut text = String::new();
        for d in refused.iter() {
            text += &format!("{} {}\n", d.code, d.message);
        }
        text
    }

    /// The Linux `/2` record as the compiler computed it before `/3` existed.
    fn recipe_2(recipe: &LinuxRecipe, base: Digest, libraries: &HostLibraries) -> Digest {
        let units = compiled_units(libraries.needs());
        let mut identity = from_canonical("{}").unwrap();
        identity["id"] = crate::recipe::SERVICES_RECIPE_ID.into();
        identity["base"] = base.to_string().into();
        identity["headers"] = libraries.runtime_headers().unwrap().to_string().into();
        identity["components"] = libraries
            .runtime_components()
            .iter()
            .map(|(name, hash)| vec![name.to_string(), hash.to_string()])
            .collect::<Vec<_>>()
            .into();
        identity["program"] = arguments(recipe.platform.compile_for(true)).into();
        let mut runtime = Vec::new();
        for unit in &units {
            let mut command = recipe.platform.compiler(
                Path::new("."),
                Path::new(CLANG_HEADERS),
                Path::new(MUSL_HEADERS),
            );
            if unit.source.ends_with(".S") {
                command.arg("-Wno-unused-command-line-argument");
            } else {
                command.arg("-fstack-clash-protection");
            }
            match unit.source {
                "static.c" => {
                    command.args(["-I.", "-DNDEBUG", "-DMI_STATIC_LIB", "-fgnu-inline-asm"]);
                }
                "rt_sched.c" => {
                    command.args(["-I.", "-DMK_MIMALLOC"]);
                }
                _ => {}
            }
            command.args(["-MD", "-MF", "compile.d", "-MT", "program.o"]);
            if unit.source.ends_with(".S") {
                command.args(["-E", "-P", unit.source, "-o", "switch.s"]);
            } else {
                command.args(["-c", unit.source, "-o", unit.object]);
            }
            runtime.push(arguments(command));
            runtime.extend(assembly(&recipe.platform, unit).map(arguments));
        }
        identity["runtime"] = runtime.into();
        let mut link = tool_command(recipe.platform.loader, LLD);
        link.args([
            "-m",
            recipe.platform.emulation,
            "-z",
            recipe.platform.max_page_size,
        ])
        .args(LINK_FLAGS)
        .args(["crt1.o", "crti.o", "program.o"])
        .args(units.iter().map(|unit| unit.object))
        .args(["libc.a", "builtins.a", "crtn.o"]);
        identity["link"] = arguments(link).into();
        digest(
            DigestKind::Recipe,
            to_canonical(&identity).unwrap().as_bytes(),
        )
    }

    #[test]
    fn a_program_without_tls_keeps_the_linux_recipe_2() {
        let base = digest(DigestKind::Recipe, b"base");
        for recipe in recipes() {
            for release in [true, false] {
                let mut extended = recipe.clone();
                let actual = attach_runtime(&mut extended, base, embedded(), release).unwrap();
                assert_eq!(actual, recipe_2(&recipe, base, &embedded()));
                assert!(extended.runtime.unwrap().linked_archives().is_empty());
            }
        }
    }

    #[test]
    fn a_linux_recipe_links_the_provider_of_its_target_or_nothing() {
        use crate::recipe::unix_provider::tests::{directory, measured, naming};
        use makoto_core::HostOp;
        let tls = HostNeeds::of(HostOp::TlsVerified);
        let base = digest(DigestKind::Recipe, b"base");
        for (index, recipe) in recipes().into_iter().enumerate() {
            let target = recipe.platform.target;
            let root = directory(&format!("linux-{}", target.name()), target, b"one");
            let list = naming(&root, target);
            let attach = |libraries: HostLibraries, release: bool| {
                attach_runtime(&mut recipe.clone(), base, libraries, release)
            };
            let named = measured(&root, target, &list, tls);
            let identity = attach(named.clone(), true).unwrap();
            assert_ne!(identity, recipe_2(&recipe, base, &named));

            // A provider this compiler does not name can be tried in a checked build. It
            // has the same recipe there, and no release.
            let unnamed = measured(&root, target, "", tls);
            assert_eq!(attach(unnamed.clone(), false).unwrap(), identity);
            let refused = refusal(attach(unnamed, true));
            assert!(
                refused.starts_with(BUILD)
                    && refused.contains("not one this compiler names for releases"),
                "{refused}"
            );

            // An installed OpenSSL with the same bytes, no runtime, and another target.
            let installed = crate::HostPrefixes {
                openssl: vec![root.clone()],
                blst: Vec::new(),
            };
            let installed = HostLibraries::measure(tls, &installed)
                .and_then(|libraries| libraries.with_stand_in_inventory(tls, b"headers"))
                .unwrap();
            let other = recipes()[1 - index].platform.target;
            let foreign = directory(&format!("linux-not-{}", target.name()), other, b"one");
            let foreign_named = measured(&foreign, other, &naming(&foreign, other), tls);
            for libraries in [installed, HostLibraries::none(), foreign_named] {
                for release in [true, false] {
                    let refused = refusal(attach(libraries.clone(), release));
                    assert!(
                        refused.starts_with(BUILD)
                            && refused.contains("requires only the embedded host runtime"),
                        "{refused}"
                    );
                }
            }
            for root in [root, foreign] {
                fs::remove_dir_all(root).unwrap();
            }
        }
    }

    #[test]
    fn only_the_provider_supplies_headers_and_archives_to_the_linux_runtime() {
        use crate::recipe::unix_provider::tests::{directory, measured, naming};
        use makoto_core::HostOp;
        let needs = HostNeeds::of(HostOp::TlsVerified).with(HostNeeds::of(HostOp::ChachaSeal));
        let [recipe, _] = recipes();
        let target = recipe.platform.target;
        let root = directory("linux-headers", target, b"one");
        let named = measured(&root, target, &naming(&root, target), needs);
        let stage = Stage::new(&std::env::temp_dir()).unwrap();
        let units = compiled_units(needs);
        let external: Vec<_> = units.iter().filter(|u| !u.includes.is_empty()).collect();
        assert_eq!(external.len(), 3);
        for (index, unit) in external.iter().enumerate() {
            let refused = refusal(source(
                &stage.0.join(format!("without-{index}")),
                unit,
                &embedded(),
            ));
            assert!(
                refused.starts_with(BUILD) && refused.contains("unexpected installed dependency")
            );
            let dir = stage.0.join(format!("with-{index}"));
            source(&dir, unit, &named).unwrap();
            assert!(dir
                .join("host-libs/openssl/include/openssl/ssl.h")
                .is_file());
            let flags = arguments(unit_command(&recipe.platform, unit));
            assert!(flags
                .windows(2)
                .any(|pair| pair == ["-I", "host-libs/openssl/include"]));
            for define in unit.defines {
                assert!(flags.contains(&format!("-D{define}")), "{flags:?}");
            }
        }
        // BLS signing also needs the headers of blst, which no provider holds.
        let signing = compiled_units(needs.with(HostNeeds::of(HostOp::BlsSign)));
        let signing = signing
            .iter()
            .find(|unit| unit.includes.len() == 2)
            .unwrap();
        assert!(refusal(source(&stage.0.join("bls"), signing, &named)).starts_with(BUILD));

        let archives = named.linked_archives();
        let report = |names: &[&str]| {
            let rules: String = names.iter().map(|name| format!("\n{name}:\n")).collect();
            format!("program: {}\n{rules}", names.join(" "))
        };
        let (ssl, crypto) = (
            "host-libs/openssl/lib/libssl.a",
            "host-libs/openssl/lib/libcrypto.a",
        );
        let exact: Vec<_> = LINK_ARGS.iter().copied().chain([ssl, crypto]).collect();
        inspect_link_for(report(&exact).as_bytes(), &[], &archives).unwrap();
        // An archive the recipe does not link, and one the linker did not read.
        assert!(inspect_link_for(report(&exact).as_bytes(), &[], &[]).is_err());
        assert!(inspect_link_for(report(LINK_ARGS).as_bytes(), &[], &archives).is_err());
        let other = report(&exact).replace(crypto, "/usr/lib/libcrypto.a");
        assert!(inspect_link_for(other.as_bytes(), &[], &archives).is_err());
        // The archives come before the C library they call.
        let link = arguments(recipe.platform.link_for(&units, &archives));
        let place = |name: &str| link.iter().position(|arg| arg == name).unwrap();
        assert!(place("program.o") < place(ssl) && place(ssl) < place(crypto));
        assert!(place(crypto) < place("libc.a"));
        fs::remove_dir_all(root).unwrap();
    }

    /// The real tools and a built provider. The recipe is that of a checked build, so the
    /// provider need not be named for releases yet.
    #[cfg(all(
        target_os = "linux",
        any(target_arch = "aarch64", target_arch = "x86_64")
    ))]
    #[test]
    #[ignore = "requires the Linux release toolchain and a built provider in MAKOTO_UNIX_CRYPTO"]
    fn a_static_program_links_the_provider_reproducibly() {
        use makoto_core::HostOp;
        let needs = HostNeeds::of(HostOp::TlsVerified).with(HostNeeds::of(HostOp::ChachaSeal));
        let recipe = crate::Recipe::for_target(Target::native().unwrap()).unwrap();
        let libs = HostLibraries::none()
            .with_unix_provider()
            .and_then(|libs| libs.inventoried(needs, &recipe))
            .unwrap()
            .restricted(needs)
            .unwrap();
        let base = recipe.digest();
        let crate::recipe::PlatformRecipe::Linux(mut linux, tools) = recipe.platform else {
            panic!("not a Linux recipe")
        };
        attach_runtime(&mut linux, base, libs, false).unwrap();
        let source = "#include <stdint.h>\n\
                      extern int64_t mk_os_tls_alpn(int64_t h, uint8_t *out, uint64_t cap);\n\
                      extern int64_t mk_os_x25519_public(const uint8_t *, uint64_t, uint8_t *, uint64_t);\n\
                      int main(void) { uint8_t b[32] = {1};\n\
                      return mk_os_x25519_public(b, 32, b, 32) == 7 && mk_os_tls_alpn(1, b, 32) == 7; }\n";
        let stage = Stage::new(&std::env::temp_dir()).unwrap();
        let [one, two] = ["one", "two"].map(|name| {
            crate::recipe::linux::build(source, &linux, &tools, &stage.0.join(name)).unwrap()
        });
        assert_eq!(one.digest, two.digest);
        println!("{} bytes, artifact {}", one.size, one.digest);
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
    fn inventory_separates_variants_with_the_same_object_name() {
        let recipe = crate::Recipe::for_target(Target::native().unwrap()).unwrap();
        let libs = HostLibraries::measure(HostNeeds::thread(), &crate::HostPrefixes::from_environment()).unwrap();
        let first = Unit {
            name: "shared.c",
            source: "shared.c",
            object: "shared.o",
            text: "#include <stdint.h>\n",
            defines: &[],
            includes: &[],
            headers: &[],
        };
        let second = Unit {
            name: "shared.c (alternate headers)",
            text: "#include <stddef.h>\n",
            ..first
        };
        let headers = crate::recipe::inventory_units(&[&first, &second], &libs, &recipe).unwrap();
        assert_eq!(headers.len(), 2);
        assert!(!headers[0].logical.is_empty());
        assert!(!headers[1].logical.is_empty());
        assert_ne!(headers[0].logical, headers[1].logical);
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
    fn runtime_build_requires_the_exact_measured_header_set() {
        let recipe = crate::Recipe::for_target(Target::native().unwrap()).unwrap();
        let needs = HostNeeds::thread();
        let libs = HostLibraries::measure(needs, &crate::HostPrefixes::from_environment()).unwrap();
        let units = crate::host_libraries::reachable_units(needs);
        let mut headers = crate::recipe::inventory_units(&units, &libs, &recipe).unwrap();
        let build = |headers: &[UnitHeaders], out: &Path| {
            let measured = libs
                .inventoried_by(needs, |_| Ok(headers.to_vec()))
                .unwrap();
            let runtime = recipe.clone().with_services_runtime(measured).unwrap();
            let source = "#include <stdint.h>\nextern int64_t mk_os_steady_ms(void);\n\
                          int main(void) { return mk_os_steady_ms() < 0; }\n";
            crate::recipe::build(source, &runtime, out)
        };
        let stage = Stage::new(&std::env::temp_dir()).unwrap();
        let artifact = build(&headers, &stage.0.join("valid")).unwrap();
        assert!(artifact.path.is_file());

        // Keep the physical files intact. Only change the inventory bound to the recipe.
        let refuse = |headers: &[UnitHeaders], message: &str| {
            let out = stage.0.join("rejected");
            let errors = build(headers, &out).unwrap_err();
            assert!(
                errors
                    .iter()
                    .any(|d| d.code == BUILD && d.message == message),
                "{errors:?}"
            );
            assert!(fs::read_dir(out).unwrap().next().is_none());
        };
        let host = units.iter().position(|u| u.source == "host.c").unwrap();
        let (name, hash) = headers[host].logical.pop_first().unwrap();
        refuse(&headers, "Linux runtime header identity changed");
        headers[host].logical.insert(name, hash);
        headers[host]
            .logical
            .insert("musl-include/unused.h".into(), hash);
        refuse(&headers, "Linux runtime read a different set of headers");
    }
}
