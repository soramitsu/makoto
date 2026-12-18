//! The two static Linux /2 recipes. Only embedded units can extend the link.
//! Header discovery runs before approval. A build stages those exact bytes and
//! compares a fresh dependency list for each translation unit.
use super::*;
use crate::host_libraries::{compiled_units, Unit, UnitHeaders};
use crate::{HostLibraries, HostNeeds};

fn supported(libs: &HostLibraries) -> Result<(), Diagnostics> {
    if libs.needs() != HostNeeds::thread() || !libs.libraries().is_empty() {
        return Err(diagnostic(
            BUILD,
            "the Linux services recipe requires only the embedded host runtime",
        ));
    }
    Ok(())
}

fn source(dir: &Path, unit: &Unit) -> Result<(), Diagnostics> {
    if !unit.includes.is_empty() || !unit.defines.is_empty() {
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
        .map_err(|_| diagnostic(IO, "could not stage the Linux host runtime"))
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
    }
}

pub(in crate::recipe) fn inventory_units(
    units: &[&Unit],
    libs: &HostLibraries,
    linux: &LinuxRecipe,
    tools: &ToolIdentities,
) -> Result<Vec<UnitHeaders>, Diagnostics> {
    supported(libs)?;
    check_tools(linux, tools)?;
    let resource = resource_dir()?;
    let clang = resource.join("include");
    let musl =
        Path::new("/usr/include").join(format!("{}-linux-musl", linux.platform.architecture));
    let stage = Stage::new(&std::env::temp_dir())?;
    let mut result = Vec::new();
    for unit in units {
        let dir = stage.0.join(unit.object);
        source(&dir, unit)?;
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
) -> Result<Digest, Diagnostics> {
    if recipe.runtime.is_some() {
        return Err(diagnostic(BUILD, "the Linux recipe already has a runtime"));
    }
    supported(&libraries)?;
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
    identity["link"] = arguments(recipe.platform.link_for(&units)).into();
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
        source(&dir, unit)?;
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
        if paths(&report, unit)? != expected || expected.len() != measured.logical.len() {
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
        assert!(supported(&HostLibraries::none()).is_err());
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
