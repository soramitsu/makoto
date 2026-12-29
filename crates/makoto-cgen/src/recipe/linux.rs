//! Static musl executable recipes for Linux hosts with Debian-style LLVM and musl packages.

mod services;
pub(super) use services::{attach_runtime, inventory_units};
use crate::host_libraries::Unit;

use super::{
    diagnostic, elf, header_paths, publish, run, Artifact, Stage, Target, ToolIdentities,
    ToolIdentity, BUILD, CLOSURE, ENV, IO,
};
use makoto_base::{digest, from_canonical, to_canonical, Diagnostics, Digest, DigestKind};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{ErrorKind, Write};
use std::path::{Component, Path, PathBuf};
use std::process::{Command, Stdio};

const CLANG: &str = "/usr/bin/clang";
const LLD: &str = "/usr/bin/ld.lld";
const ENVIRONMENT: &[(&str, &str)] = &[("LC_ALL", "C"), ("SOURCE_DATE_EPOCH", "0")];
const LOADER_ARGS: &[&str] = &["--inhibit-cache"];
const HEADERS: &[&str] = &[
    "stdint.h",
    "stddef.h",
    "stdio.h",
    "stdlib.h",
    "limits.h",
    "string.h",
    "stdbool.h",
];
const COMPILE_FLAGS: &[&str] = &[
    "--no-default-config",
    "-std=c11",
    "-O3",
    "-fwrapv",
    "-fno-strict-aliasing",
    "-Wall",
    "-Wextra",
    "-Werror",
    "-Wdate-time",
    "-Wno-infinite-recursion",
    "-fno-stack-protector",
    "-fno-builtin",
    "-fno-modules",
    "-fno-autolink",
    "-fno-gnu-inline-asm",
    "-fno-pic",
    "-fno-pie",
    "-fintegrated-cc1",
    "-fintegrated-as",
    "-nostdinc",
];
const COMPILE_OUTPUT: &[&str] = &[
    "-MD",
    "-MF",
    "compile.d",
    "-MT",
    "program.o",
    "-c",
    "program.c",
    "-o",
    "program.o",
];
const LINK_FLAGS: &[&str] = &[
    "--static",
    "--no-undefined",
    "--fatal-warnings",
    "--build-id=none",
    "-z",
    "noexecstack",
    "-e",
    "_start",
    "--dependency-file=link.d",
    "-o",
    "program",
];
const LINK_ARGS: &[&str] = &[
    "crt1.o",
    "crti.o",
    "program.o",
    "libc.a",
    "builtins.a",
    "crtn.o",
];
const CLANG_HEADERS: &str = "clang-include";
const MUSL_HEADERS: &str = "musl-include";

#[derive(Clone)]
struct Platform {
    target: Target,
    architecture: &'static str,
    march: &'static str,
    emulation: &'static str,
    max_page_size: &'static str,
    machine: u16,
    loader: &'static str,
}

impl Platform {
    fn select(target: Target) -> Result<Self, Diagnostics> {
        let platform = match target {
            Target::Arm64LinuxMusl if cfg!(all(target_os = "linux", target_arch = "aarch64")) => {
                Self {
                    target,
                    architecture: "aarch64",
                    march: "armv8-a",
                    emulation: "aarch64linux",
                    max_page_size: "max-page-size=65536",
                    machine: elf::AARCH64,
                    loader: "/lib/ld-linux-aarch64.so.1",
                }
            }
            Target::X86_64LinuxMusl if cfg!(all(target_os = "linux", target_arch = "x86_64")) => {
                Self {
                    target,
                    architecture: "x86_64",
                    march: "x86-64",
                    emulation: "elf_x86_64",
                    max_page_size: "max-page-size=4096",
                    machine: elf::X86_64,
                    loader: "/lib64/ld-linux-x86-64.so.2",
                }
            }
            _ => {
                return Err(diagnostic(
                    ENV,
                    "the selected Linux native recipe requires a matching Linux host",
                ))
            }
        };
        Ok(platform)
    }

    fn compiler(&self, resource: &Path, clang_include: &Path, musl_include: &Path) -> Command {
        let mut command = tool_command(self.loader, CLANG);
        command
            .args(COMPILE_FLAGS)
            .args(["-target", self.target.name()])
            .arg(format!("-march={}", self.march))
            .arg("-resource-dir")
            .arg(resource)
            .arg("-isystem")
            .arg(clang_include)
            .arg("-isystem")
            .arg(musl_include);
        command
    }

    fn compile_program(&self) -> Command {
        self.compile_for(false)
    }

    fn compile_for(&self, runtime: bool) -> Command {
        let mut command = self.compiler(
            Path::new("."),
            Path::new(CLANG_HEADERS),
            Path::new(MUSL_HEADERS),
        );
        if runtime {
            command.arg("-fstack-clash-protection");
            // Keep the generated object's atomic operations within the
            // ARMv8-A baseline without importing compiler dispatch helpers.
            if self.machine == elf::AARCH64 {
                command.arg("-mno-outline-atomics");
            }
        }
        command.args(COMPILE_OUTPUT);
        command
    }

    fn linker(&self) -> Command {
        self.link_for(&[], &[])
    }

    /// The link of `units` and the staged `archives` of a provider, which come before the
    /// C library they call.
    fn link_for(&self, units: &[&Unit], archives: &[PathBuf]) -> Command {
        let mut command = tool_command(self.loader, LLD);
        command
            .args(["-m", self.emulation, "-z", self.max_page_size])
            .args(LINK_FLAGS)
            .args(&LINK_ARGS[..3])
            .args(units.iter().map(|unit| unit.object))
            .args(archives)
            .args(&LINK_ARGS[3..]);
        command
    }
}

#[derive(Clone)]
struct Input {
    path: PathBuf,
    digest: Digest,
}

#[derive(Clone)]
pub(super) struct LinuxRecipe {
    pub(super) runtime: Option<Box<crate::HostLibraries>>,
    platform: Platform,
    headers: BTreeMap<PathBuf, Input>,
    link_inputs: BTreeMap<PathBuf, Input>,
    compiler_libraries: BTreeSet<PathBuf>,
    linker_libraries: BTreeSet<PathBuf>,
    tool_libraries: BTreeMap<PathBuf, Digest>,
}

fn command(path: &str) -> Command {
    let mut command = Command::new(path);
    command.env_clear().envs(ENVIRONMENT.iter().copied());
    command.current_dir("/").stdin(Stdio::null());
    command
}

fn tool_command(loader: &str, name: &str) -> Command {
    let mut command = command(loader);
    command.args(LOADER_ARGS).arg(name);
    command
}

fn file_digest(path: &Path) -> Result<Digest, Diagnostics> {
    fs::read(path)
        .map(|bytes| digest(DigestKind::Tool, &bytes))
        .map_err(|_| {
            diagnostic(
                ENV,
                &format!("cannot read Linux native input {}", path.display()),
            )
        })
}

pub(super) fn require_empty_preload() -> Result<(), Diagnostics> {
    match fs::read("/etc/ld.so.preload") {
        Ok(bytes) if bytes.is_empty() => Ok(()),
        Err(error) if error.kind() == ErrorKind::NotFound => Ok(()),
        _ => Err(diagnostic(
            ENV,
            "the Linux native recipe requires an empty system loader preload configuration",
        )),
    }
}

pub(super) fn libraries(loader: &str, tool: &str) -> Result<BTreeSet<PathBuf>, Diagnostics> {
    let mut command = command(loader);
    command.args(LOADER_ARGS).args(["--list", tool]);
    let bytes = run(
        &mut command,
        Path::new("/"),
        ENV,
        "could not identify libraries loaded by the Linux native tool",
    )?;
    let error = || diagnostic(ENV, "unrecognized Linux tool loader inventory");
    let mut paths = BTreeSet::from([PathBuf::from(loader)]);
    let text = std::str::from_utf8(&bytes).map_err(|_| error())?;
    for line in text.lines() {
        let (entry, address) = line.trim().rsplit_once("(0x").ok_or_else(error)?;
        let address = address.strip_suffix(')').ok_or_else(error)?;
        if address.is_empty() || !address.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err(error());
        }
        let entry = entry.trim_end();
        if matches!(entry, "" | "linux-vdso.so.1") {
            continue;
        }
        let path = entry.split_once(" => ").map_or(entry, |(_, path)| path);
        let path = PathBuf::from(path);
        if !path.is_absolute()
            || !path.starts_with("/usr/lib")
                && !path.starts_with("/lib")
                && !path.starts_with("/lib64")
        {
            return Err(error());
        }
        paths.insert(path.canonicalize().map_err(|_| error())?);
    }
    if paths.len() < 2 {
        return Err(error());
    }
    Ok(paths)
}

fn version(loader: &str, tool: &str, marker: &str) -> Result<ToolIdentity, Diagnostics> {
    let mut command = tool_command(loader, tool);
    if tool == CLANG {
        command.arg("--no-default-config");
    }
    command.arg("--version");
    let output = run(
        &mut command,
        Path::new("/"),
        ENV,
        "could not identify the selected Linux native tool",
    )?;
    let version = std::str::from_utf8(&output)
        .ok()
        .and_then(|text| text.lines().next())
        .filter(|line| line.is_ascii() && !line.contains('/') && line.contains(marker))
        .ok_or_else(|| diagnostic(ENV, "unrecognized Linux native tool version"))?;
    Ok(ToolIdentity {
        version: version.to_owned(),
        digest: file_digest(Path::new(tool))?,
    })
}

// Discover the versioned resource directory adjacent to Debian's clang executable. Passing
// the real directory explicitly also avoids tool searches relative to the glibc loader.
fn resource_dir() -> Result<PathBuf, Diagnostics> {
    let error = || diagnostic(ENV, "unrecognized Linux Clang resource directory");
    let clang = Path::new(CLANG).canonicalize().map_err(|_| error())?;
    let prefix = clang.parent().and_then(Path::parent).ok_or_else(error)?;
    if prefix.parent() != Some(Path::new("/usr/lib"))
        || !prefix
            .file_name()
            .and_then(|name| name.to_str())
            .is_some_and(|name| name.starts_with("llvm-"))
    {
        return Err(error());
    }
    let mut resources = fs::read_dir(prefix.join("lib/clang"))
        .map_err(|_| error())?
        .filter_map(Result::ok)
        .map(|entry| entry.path())
        .filter(|path| path.join("include/stddef.h").is_file());
    let resource = resources.next().ok_or_else(error)?;
    if resources.next().is_some() {
        return Err(error());
    }
    Ok(resource)
}

fn collect_headers(
    platform: &Platform,
    resource: &Path,
    musl_include: &Path,
) -> Result<BTreeMap<PathBuf, Input>, Diagnostics> {
    let clang_include = resource.join("include");
    let error = || diagnostic(ENV, "could not inventory Linux Clang and musl headers");
    let mut command = platform.compiler(resource, &clang_include, musl_include);
    let mut child = command
        .args(["-M", "-MT", "program.o", "-x", "c", "-"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .map_err(|_| error())?;
    let mut probe = String::new();
    for header in HEADERS {
        probe.push_str(&format!("#include <{header}>\n"));
    }
    let written = child
        .stdin
        .take()
        .ok_or_else(error)?
        .write_all(probe.as_bytes());
    let output = child.wait_with_output().map_err(|_| error())?;
    if written.is_err() || !output.status.success() {
        return Err(error());
    }
    let mut headers = BTreeMap::new();
    for path in header_paths(&output.stdout)? {
        if path == Path::new("-") {
            continue;
        }
        let logical = if let Ok(suffix) = path.strip_prefix(&clang_include) {
            header_name(CLANG_HEADERS, suffix)?
        } else if let Ok(suffix) = path.strip_prefix(musl_include) {
            header_name(MUSL_HEADERS, suffix)?
        } else {
            return Err(diagnostic(
                ENV,
                "a Linux native header is outside the selected sysroot",
            ));
        };
        headers.insert(
            logical,
            Input {
                digest: file_digest(&path)?,
                path,
            },
        );
    }
    if headers.is_empty() {
        return Err(error());
    }
    Ok(headers)
}

fn header_name(directory: &str, suffix: &Path) -> Result<PathBuf, Diagnostics> {
    if suffix.as_os_str().is_empty()
        || !suffix
            .components()
            .all(|c| matches!(c, Component::Normal(_)))
    {
        return Err(diagnostic(ENV, "invalid Linux native header name"));
    }
    Ok(Path::new(directory).join(suffix))
}

fn records(inputs: &BTreeMap<PathBuf, Input>) -> Vec<Vec<String>> {
    inputs
        .iter()
        .map(|(name, input)| vec![name.display().to_string(), input.digest.to_string()])
        .collect()
}

pub(super) fn measure(
    target: Target,
) -> Result<(LinuxRecipe, ToolIdentities, Digest), Diagnostics> {
    let platform = Platform::select(target)?;
    require_empty_preload()?;
    let compiler_libraries = libraries(platform.loader, CLANG)?;
    let linker_libraries = libraries(platform.loader, LLD)?;
    let mut tool_libraries = BTreeMap::new();
    for path in compiler_libraries.union(&linker_libraries) {
        tool_libraries.insert(path.clone(), file_digest(path)?);
    }

    let resource = resource_dir()?;
    let multiarch = format!("{}-linux-musl", platform.architecture);
    let headers = collect_headers(
        &platform,
        &resource,
        &Path::new("/usr/include").join(&multiarch),
    )?;
    let musl_lib = Path::new("/usr/lib").join(&multiarch);
    let builtins = resource.join(format!(
        "lib/linux/libclang_rt.builtins-{}.a",
        platform.architecture
    ));
    let mut link_inputs = BTreeMap::new();
    for (name, path) in [
        ("crt1.o", musl_lib.join("crt1.o")),
        ("crti.o", musl_lib.join("crti.o")),
        ("crtn.o", musl_lib.join("crtn.o")),
        ("libc.a", musl_lib.join("libc.a")),
        ("builtins.a", builtins),
    ] {
        link_inputs.insert(
            PathBuf::from(name),
            Input {
                digest: file_digest(&path)?,
                path,
            },
        );
    }
    let identity_error = || diagnostic(ENV, "invalid Linux native recipe identity");
    let mut sdk = from_canonical("{}").map_err(|_| identity_error())?;
    sdk["headers"] = records(&headers).into();
    sdk["link_inputs"] = records(&link_inputs).into();
    let sdk_records = to_canonical(&sdk).map_err(|_| identity_error())?;
    let tools = ToolIdentities {
        cc: version(platform.loader, CLANG, "clang version ")?,
        linker: version(platform.loader, LLD, "LLD ")?,
        sdk: ToolIdentity {
            version: "musl+compiler-rt/1".to_owned(),
            digest: digest(DigestKind::Tool, sdk_records.as_bytes()),
        },
        inspector: digest(DigestKind::Tool, include_bytes!("elf.rs")),
    };

    let mut identity = from_canonical("{}").map_err(|_| identity_error())?;
    identity["id"] = target.recipe_id().into();
    identity["target"] = target.name().into();
    identity["stage"] = "S0".into();
    identity["tools"] = [
        (CLANG, &tools.cc),
        (LLD, &tools.linker),
        ("sysroot", &tools.sdk),
    ]
    .into_iter()
    .map(|(name, tool)| {
        vec![
            name.to_owned(),
            tool.version.clone(),
            tool.digest.to_string(),
        ]
    })
    .collect::<Vec<_>>()
    .into();
    identity["elf_inspector"] = tools.inspector.to_string().into();
    identity["tool_loader"] = std::iter::once(platform.loader)
        .chain(LOADER_ARGS.iter().copied())
        .collect::<Vec<_>>()
        .into();
    identity["tool_libraries"] = tool_libraries
        .iter()
        .map(|(path, digest)| vec![path.display().to_string(), digest.to_string()])
        .collect::<Vec<_>>()
        .into();
    identity["compiler_libraries"] = compiler_libraries
        .iter()
        .map(|p| p.display().to_string())
        .collect::<Vec<_>>()
        .into();
    identity["linker_libraries"] = linker_libraries
        .iter()
        .map(|p| p.display().to_string())
        .collect::<Vec<_>>()
        .into();
    identity["environment"] = ENVIRONMENT
        .iter()
        .map(|&(name, value)| vec![name, value])
        .collect::<Vec<_>>()
        .into();
    let arguments = |command: Command| {
        command
            .get_args()
            .map(|arg| arg.to_string_lossy().into_owned())
            .collect::<Vec<_>>()
    };
    identity["compile"] = arguments(platform.compile_program()).into();
    identity["link"] = arguments(platform.linker()).into();
    let bytes = to_canonical(&identity).map_err(|_| identity_error())?;
    let recipe = LinuxRecipe {
        runtime: None,
        platform,
        headers,
        link_inputs,
        compiler_libraries,
        linker_libraries,
        tool_libraries,
    };
    Ok((recipe, tools, digest(DigestKind::Recipe, bytes.as_bytes())))
}

fn check_tools(recipe: &LinuxRecipe, tools: &ToolIdentities) -> Result<(), Diagnostics> {
    require_empty_preload()?;
    let changed = || {
        diagnostic(
            BUILD,
            "a Linux native tool or loaded library changed after recipe selection",
        )
    };
    if file_digest(Path::new(CLANG))? != tools.cc.digest
        || file_digest(Path::new(LLD))? != tools.linker.digest
    {
        return Err(changed());
    }
    for (path, expected) in &recipe.tool_libraries {
        if file_digest(path)? != *expected {
            return Err(changed());
        }
    }
    if libraries(recipe.platform.loader, CLANG)? != recipe.compiler_libraries
        || libraries(recipe.platform.loader, LLD)? != recipe.linker_libraries
    {
        return Err(changed());
    }
    Ok(())
}

fn verified_bytes(input: &Input) -> Result<Vec<u8>, Diagnostics> {
    let bytes = fs::read(&input.path)
        .map_err(|_| diagnostic(IO, "could not read a measured Linux native input"))?;
    if digest(DigestKind::Tool, &bytes) != input.digest {
        return Err(diagnostic(
            BUILD,
            "a Linux native input changed after recipe selection",
        ));
    }
    Ok(bytes)
}

fn is_relocatable(bytes: &[u8], machine: u16) -> bool {
    bytes.starts_with(b"\x7fELF\x02\x01\x01")
        && bytes.get(16..18) == Some(&1_u16.to_le_bytes())
        && bytes.get(18..20) == Some(&machine.to_le_bytes())
}

#[cfg(test)]
fn inspect_link_inputs(bytes: &[u8]) -> Result<(), Diagnostics> {
    inspect_link_for(bytes, &[], &[])
}

fn inspect_link_for(
    bytes: &[u8],
    units: &[&Unit],
    archives: &[PathBuf],
) -> Result<(), Diagnostics> {
    let error = || diagnostic(BUILD, "unrecognized Linux linker dependency inventory");
    let text = std::str::from_utf8(bytes)
        .map_err(|_| error())?
        .replace("\\\n", "");
    let mut lines = text.lines();
    let first = lines
        .next()
        .and_then(|line| line.strip_prefix("program:"))
        .ok_or_else(error)?;
    let reported: BTreeSet<_> = first.split_ascii_whitespace().collect();
    let archives: Vec<_> = archives
        .iter()
        .map(|path| path.to_str().ok_or_else(error))
        .collect::<Result<_, _>>()?;
    let expected: BTreeSet<_> = LINK_ARGS
        .iter()
        .copied()
        .chain(units.iter().map(|unit| unit.object))
        .chain(archives)
        .collect();
    if reported != expected {
        return Err(error());
    }
    let mut rules = BTreeSet::new();
    for line in lines.filter(|line| !line.is_empty()) {
        let name = line.strip_suffix(':').ok_or_else(error)?;
        if !rules.insert(name) {
            return Err(error());
        }
    }
    if rules != expected {
        return Err(error());
    }
    Ok(())
}

pub(super) fn build(
    c_source: &str,
    recipe: &LinuxRecipe,
    tools: &ToolIdentities,
    out_dir: &Path,
) -> Result<Artifact, Diagnostics> {
    check_tools(recipe, tools)?;
    let stage = Stage::new(out_dir)?;
    let path = &stage.0;
    for (name, input) in &recipe.headers {
        let destination = path.join(name);
        let bytes = verified_bytes(input)?;
        fs::create_dir_all(
            destination
                .parent()
                .expect("headers are staged in a subdirectory"),
        )
        .and_then(|()| fs::write(destination, bytes))
        .map_err(|_| diagnostic(IO, "could not stage a measured Linux native header"))?;
    }
    fs::write(path.join("program.c"), c_source)
        .map_err(|_| diagnostic(IO, "could not stage generated C for Linux"))?;
    let mut compiler = recipe.platform.compile_for(recipe.runtime.is_some());
    run(
        &mut compiler,
        path,
        BUILD,
        "Clang did not compile the generated C for Linux",
    )?;
    let deps = fs::read(path.join("compile.d"))
        .map_err(|_| diagnostic(IO, "could not read Linux compiler dependencies"))?;
    let mut headers: BTreeSet<_> = header_paths(&deps)?.into_iter().collect();
    if !headers.remove(Path::new("program.c"))
        || headers
            .iter()
            .any(|header| !recipe.headers.contains_key(header))
    {
        return Err(diagnostic(BUILD, "Linux Clang read an unmeasured input"));
    }
    let object = fs::read(path.join("program.o"))
        .map_err(|_| diagnostic(IO, "could not read the generated Linux object"))?;
    let units = if let Some(libraries) = &recipe.runtime {
        elf::inspect_services_object(&object, recipe.platform.machine)
            .map_err(|message| diagnostic(CLOSURE, message))?;
        services::compile(path, &recipe.platform, libraries)?
    } else {
        elf::inspect_object(&object, recipe.platform.machine)
            .map_err(|message| diagnostic(CLOSURE, message))?;
        Vec::new()
    };
    for (name, input) in &recipe.link_inputs {
        let bytes = verified_bytes(input)?;
        let is_archive = name.extension().is_some_and(|extension| extension == "a");
        let valid = if is_archive {
            bytes.starts_with(b"!<arch>\n")
        } else {
            is_relocatable(&bytes, recipe.platform.machine)
        };
        if !valid {
            return Err(diagnostic(BUILD, "a Linux runtime input is not a regular archive or a relocatable ELF object for the target"));
        }
        fs::write(path.join(name), bytes)
            .map_err(|_| diagnostic(IO, "could not stage a measured Linux linker input"))?;
    }
    let archives = recipe
        .runtime
        .as_deref()
        .map_or_else(Vec::new, crate::HostLibraries::linked_archives);
    let mut linker = recipe.platform.link_for(&units, &archives);
    run(
        &mut linker,
        path,
        BUILD,
        "LLD did not link the selected Linux ELF executable",
    )?;
    let report = fs::read(path.join("link.d"))
        .map_err(|_| diagnostic(IO, "could not read the Linux linker dependency inventory"))?;
    inspect_link_for(&report, &units, &archives)?;
    let bytes = fs::read(path.join("program"))
        .map_err(|_| diagnostic(IO, "could not read the linked Linux executable"))?;
    elf::inspect(&bytes, recipe.platform.machine)
        .map_err(|message| diagnostic(CLOSURE, message))?;
    publish(&stage, out_dir, c_source)
}

#[cfg(test)]
mod input_tests;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn checks_exact_lld_input_inventory() {
        let report = "program: \\\n crt1.o \\\n crti.o \\\n program.o \\\n libc.a \\\n builtins.a \\\n crtn.o\n\ncrt1.o:\n\ncrti.o:\n\nprogram.o:\n\nlibc.a:\n\nbuiltins.a:\n\ncrtn.o:\n";
        assert!(inspect_link_inputs(report.as_bytes()).is_ok());
        for changed in [
            report.replace("libc.a", "libc.so"),
            report.replace("\ncrti.o:\n", "\n"),
            format!("{report}unknown.a:\n"),
        ] {
            assert!(inspect_link_inputs(changed.as_bytes()).is_err());
        }
    }

    #[cfg(all(
        target_os = "linux",
        any(target_arch = "aarch64", target_arch = "x86_64")
    ))]
    #[test]
    #[ignore = "requires Clang, LLD, the musl development sysroot and compiler-rt"]
    fn static_libc_does_not_expand_generated_program_runtime() {
        let target = Target::native().unwrap();
        let recipe = super::super::Recipe::for_target(target).unwrap();
        let scratch = Stage::new(&std::env::temp_dir()).unwrap();
        let denied = [
            "#include <stdlib.h>\nint main(void) { return system(\"true\"); }\n",
            "#include <stdio.h>\nint main(void) { return fopen(\"unexpected\", \"r\") == 0; }\n",
        ];
        for program in denied {
            let diagnostics = super::super::build(program, &recipe, &scratch.0).unwrap_err();
            assert!(
                diagnostics.iter().any(|d| d.code == CLOSURE),
                "{diagnostics:?}"
            );
        }
        assert!(fs::read_dir(&scratch.0).unwrap().next().is_none());
        let allowed =
            "#include <stdio.h>\nint main(void) { return fputs(\"hello\", stdout) < 0; }\n";
        assert!(super::super::build(allowed, &recipe, &scratch.0)
            .unwrap()
            .path
            .is_file());
    }
}
