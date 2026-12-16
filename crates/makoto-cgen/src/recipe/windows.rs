//! Windows recipes link checked COFF with the compiler-owned runtime and Kernel32 imports.

pub(crate) mod services;
pub(crate) mod provider;

use super::{
    diagnostic, linux, pe, run_output, Artifact, Stage, Target, ToolIdentities, ToolIdentity,
    BUILD, CLOSURE, ENV, IO,
};
use crate::emit::MAIN_WITH_ARGS;
use makoto_base::{digest, from_canonical, to_canonical, Diagnostics, Digest, DigestKind};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

const ENVIRONMENT: &[(&str, &str)] = &[("LC_ALL", "C"), ("SOURCE_DATE_EPOCH", "0")];
const MAC_LOADER_ENV: (&str, &str) = ("DYLD_PRINT_LIBRARIES", "1");
const WINDOWS_ROOT_ENV: (&str, &str) = ("SystemRoot", "C:\\Windows");
const WINDOWS_TEMP_VARS: &[&str] = &["TEMP", "TMP"];
const LINUX_LOADER_ARG: &str = "--inhibit-cache";
const HEADERS: &[(&str, &str)] = &[
    ("include/limits.h", include_str!("windows/include/limits.h")),
    (
        "include/stdbool.h",
        include_str!("windows/include/stdbool.h"),
    ),
    ("include/stddef.h", include_str!("windows/include/stddef.h")),
    ("include/stdint.h", include_str!("windows/include/stdint.h")),
    ("include/stdio.h", include_str!("windows/include/stdio.h")),
    ("include/stdlib.h", include_str!("windows/include/stdlib.h")),
    ("include/string.h", include_str!("windows/include/string.h")),
];
const RUNTIME: &[(&str, &str)] = &[
    ("kernel32.def", include_str!("windows/kernel32.def")),
    ("runtime.c", include_str!("windows/runtime.c")),
    ("stack.S", include_str!("windows/stack.S")),
];
const COMMON_CLANG: &[&str] = &[
    "--no-default-config",
    "-fintegrated-cc1",
    "-fintegrated-as",
    "-nostdinc",
];
const C_FLAGS: &[&str] = &[
    "-std=c11",
    "-O3",
    "-ffreestanding",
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
    "-ffunction-sections",
    "-fdata-sections",
    "-isystem",
    "include",
];
const PROGRAM_FLAGS: &[&str] = &[
    "-Dmain=makoto_main",
    "-DMK_CRC64_TEST_PORTABLE",
    "-DMK_CCITT_TEST_PORTABLE",
];
const HARNESS_FLAG: &str = "-DMAKOTO_HARNESS";
const STACK_PREPROCESS: &[&str] = &[
    "-MD",
    "-MF",
    "stack.d",
    "-MT",
    "program.o",
    "-E",
    "-P",
    "stack.S",
    "-o",
    "stack-preprocessed.s",
];
const STACK_ASSEMBLE: &[&str] = &[
    "-Wno-unused-command-line-argument",
    "-c",
    "-x",
    "assembler",
    "stack-preprocessed.s",
    "-o",
    "stack.obj",
];
const LINK_FLAGS: &[&str] = &[
    "/nodefaultlib",
    "/subsystem:console",
    "/entry:makoto_entry",
    "/incremental:no",
    "/dynamicbase",
    "/nxcompat",
    "/highentropyva",
    "/timestamp:0",
    "/opt:ref",
    "/manifest:no",
    "/WX",
    "/out:program.exe",
    "program.obj",
    "runtime.obj",
    "stack.obj",
    "kernel32.lib",
];
const IMPORT_FLAGS: &[&str] = &["/lib", "/def:kernel32.def", "/out:kernel32.lib"];

#[derive(Clone)]
struct Platform {
    target: Target,
    march: &'static str,
    machine: u16,
    link_machine: &'static str,
}

impl Platform {
    fn select(target: Target) -> Result<Self, Diagnostics> {
        match target {
            Target::Arm64Windows => Ok(Self {
                target,
                march: "armv8-a",
                machine: pe::ARM64,
                link_machine: "/machine:arm64",
            }),
            Target::X86_64Windows => Ok(Self {
                target,
                march: "x86-64",
                machine: pe::X86_64,
                link_machine: "/machine:x64",
            }),
            _ => Err(diagnostic(ENV, "unknown Windows native target")),
        }
    }
}

#[derive(Clone)]
struct HostTools {
    compiler: &'static str,
    linker: &'static str,
    linux_loader: Option<&'static str>,
}

impl HostTools {
    fn select() -> Result<Self, Diagnostics> {
        if cfg!(target_os = "windows") {
            Ok(Self {
                compiler: "C:/Program Files/LLVM/bin/clang.exe",
                linker: "C:/Program Files/LLVM/bin/lld-link.exe",
                linux_loader: None,
            })
        } else if cfg!(target_os = "macos") {
            let (compiler, linker) = if cfg!(target_arch = "aarch64") {
                (
                    "/opt/homebrew/opt/llvm@21/bin/clang",
                    "/opt/homebrew/opt/lld@21/bin/lld-link",
                )
            } else {
                (
                    "/usr/local/opt/llvm@21/bin/clang",
                    "/usr/local/opt/lld@21/bin/lld-link",
                )
            };
            Ok(Self {
                compiler,
                linker,
                linux_loader: None,
            })
        } else if cfg!(target_os = "linux") {
            let loader = if cfg!(target_arch = "aarch64") {
                "/lib/ld-linux-aarch64.so.1"
            } else if cfg!(target_arch = "x86_64") {
                "/lib64/ld-linux-x86-64.so.2"
            } else {
                return Err(diagnostic(
                    ENV,
                    "no Windows cross-tool recipe for this Linux host architecture",
                ));
            };
            Ok(Self {
                compiler: "/usr/bin/clang",
                linker: "/usr/bin/lld-link",
                linux_loader: Some(loader),
            })
        } else {
            Err(diagnostic(
                ENV,
                "no Windows native recipe for this build host",
            ))
        }
    }

    fn command(&self, tool: &str) -> Command {
        let mut command = if let Some(loader) = self.linux_loader {
            let mut command = Command::new(loader);
            command.args([LINUX_LOADER_ARG, tool]);
            command
        } else {
            Command::new(tool)
        };
        command
            .env_clear()
            .envs(ENVIRONMENT.iter().copied())
            .stdin(Stdio::null());
        if cfg!(target_os = "macos") {
            command.env(MAC_LOADER_ENV.0, MAC_LOADER_ENV.1);
        } else if cfg!(target_os = "windows") {
            command.env(WINDOWS_ROOT_ENV.0, WINDOWS_ROOT_ENV.1);
        }
        command
    }

    fn dependencies(&self, tool: &str, output: &Output) -> Result<BTreeSet<PathBuf>, Diagnostics> {
        if let Some(loader) = self.linux_loader {
            linux::libraries(loader, tool)
        } else if cfg!(target_os = "macos") {
            dyld_dependencies(tool, &output.stderr)
        } else {
            windows_llvm_dlls(tool)
        }
    }
}

#[derive(Clone)]
pub(super) struct WindowsRecipe {
    pub(super) services: bool,
    pub(super) provider: Option<crate::HostLibrary>,
    platform: Platform,
    host: HostTools,
    compiler_libraries: BTreeSet<PathBuf>,
    linker_libraries: BTreeSet<PathBuf>,
    tool_libraries: BTreeMap<PathBuf, Digest>,
}

fn dyld_dependencies(tool: &str, report: &[u8]) -> Result<BTreeSet<PathBuf>, Diagnostics> {
    let error = || {
        diagnostic(
            ENV,
            "could not account for libraries loaded by the Windows cross-tool",
        )
    };
    let tool = Path::new(tool).canonicalize().map_err(|_| error())?;
    let report = std::str::from_utf8(report).map_err(|_| error())?;
    let mut loaded = BTreeSet::new();
    let mut saw_tool = false;
    for line in report.lines().filter(|line| line.starts_with("dyld[")) {
        let (_, entry) = line.split_once("]: ").ok_or_else(error)?;
        // Newer dyld versions also report shared-cache entries moved to delayed loading.
        if entry.starts_with("move loaded to delayed: ") {
            continue;
        }
        let (_, path) = entry.split_once("> ").ok_or_else(error)?;
        let path = Path::new(path);
        if !path.is_absolute() {
            return Err(error());
        }
        // The dylibs in the Darwin shared cache are part of the host OS assumption.
        if path.starts_with("/usr/lib") || path.starts_with("/System/Library") {
            continue;
        }
        let path = path.canonicalize().map_err(|_| error())?;
        if path == tool {
            saw_tool = true;
        } else {
            loaded.insert(path);
        }
    }
    if !saw_tool {
        return Err(error());
    }
    Ok(loaded)
}

fn windows_llvm_dlls(tool: &str) -> Result<BTreeSet<PathBuf>, Diagnostics> {
    let error = || {
        diagnostic(
            ENV,
            "could not inventory DLLs supplied with the Windows LLVM installation",
        )
    };
    let directory = Path::new(tool).parent().ok_or_else(error)?;
    let mut libraries = BTreeSet::new();
    // Windows system DLLs are part of the OS assumption. The process receives no PATH
    // and runs in a stage containing no DLLs. Pin the LLVM installation's DLLs.
    for entry in fs::read_dir(directory).map_err(|_| error())? {
        let path = entry.map_err(|_| error())?.path();
        if path
            .extension()
            .and_then(|part| part.to_str())
            .is_some_and(|part| part.eq_ignore_ascii_case("dll"))
        {
            libraries.insert(path);
        }
    }
    Ok(libraries)
}

fn file_digest(path: &Path) -> Result<Digest, Diagnostics> {
    fs::read(path)
        .map(|bytes| digest(DigestKind::Tool, &bytes))
        .map_err(|_| {
            diagnostic(
                ENV,
                &format!("cannot read Windows native tool input {}", path.display()),
            )
        })
}

fn version(
    host: &HostTools,
    tool: &str,
    marker: &str,
) -> Result<(ToolIdentity, BTreeSet<PathBuf>), Diagnostics> {
    let mut command = host.command(tool);
    if tool == host.compiler {
        command.arg("--no-default-config");
    }
    command.arg("--version");
    let directory = Path::new(tool)
        .parent()
        .expect("fixed LLVM tools have a parent directory");
    let output = run_output(
        &mut command,
        directory,
        ENV,
        "could not identify the selected Windows native tool",
    )?;
    let version = std::str::from_utf8(&output.stdout)
        .ok()
        .and_then(|text| text.lines().next())
        .filter(|line| {
            line.is_ascii()
                && !line.bytes().any(|byte| byte.is_ascii_control())
                && line.contains(marker)
        })
        .ok_or_else(|| diagnostic(ENV, "unrecognized Windows native tool version"))?;
    let identity = ToolIdentity {
        version: version.to_owned(),
        digest: file_digest(Path::new(tool))?,
    };
    Ok((identity, host.dependencies(tool, &output)?))
}

pub(super) fn measure(
    target: Target,
) -> Result<(WindowsRecipe, ToolIdentities, Digest), Diagnostics> {
    let platform = Platform::select(target)?;
    let host = HostTools::select()?;
    if host.linux_loader.is_some() {
        linux::require_empty_preload()?;
    }
    let (cc, compiler_libraries) = version(&host, host.compiler, "clang version ")?;
    let (linker, linker_libraries) = version(&host, host.linker, "LLD ")?;
    let mut tool_libraries = BTreeMap::new();
    for path in compiler_libraries.union(&linker_libraries) {
        tool_libraries.insert(path.clone(), file_digest(path)?);
    }

    let error = || diagnostic(ENV, "invalid Windows native recipe identity");
    let mut sdk = from_canonical("{}").map_err(|_| error())?;
    for &(name, text) in HEADERS.iter().chain(RUNTIME) {
        sdk[name] = digest(DigestKind::Tool, text.as_bytes()).to_string().into();
    }
    let sdk_records = to_canonical(&sdk).map_err(|_| error())?;
    let tools = ToolIdentities {
        cc,
        linker,
        sdk: ToolIdentity {
            version: "embedded-kernel32-runtime/1".to_owned(),
            digest: digest(DigestKind::Tool, sdk_records.as_bytes()),
        },
        inspector: digest(DigestKind::Tool, include_bytes!("pe.rs")),
    };

    let mut identity = from_canonical("{}").map_err(|_| error())?;
    identity["id"] = target.recipe_id().into();
    identity["target"] = target.name().into();
    identity["stage"] = "S0".into();
    identity["tools"] = [
        (host.compiler, &tools.cc),
        (host.linker, &tools.linker),
        ("embedded-runtime", &tools.sdk),
    ]
    .into_iter()
    .map(|(path, tool)| {
        vec![
            path.to_owned(),
            tool.version.clone(),
            tool.digest.to_string(),
        ]
    })
    .collect::<Vec<_>>()
    .into();
    identity["pe_inspector"] = tools.inspector.to_string().into();
    identity["tool_libraries"] = tool_libraries
        .iter()
        .map(|(path, hash)| vec![path.display().to_string(), hash.to_string()])
        .collect::<Vec<_>>()
        .into();
    identity["compiler_libraries"] = compiler_libraries
        .iter()
        .map(|path| path.display().to_string())
        .collect::<Vec<_>>()
        .into();
    identity["linker_libraries"] = linker_libraries
        .iter()
        .map(|path| path.display().to_string())
        .collect::<Vec<_>>()
        .into();
    identity["environment"] = ENVIRONMENT
        .iter()
        .copied()
        .chain(cfg!(target_os = "macos").then_some(MAC_LOADER_ENV))
        .chain(cfg!(target_os = "windows").then_some(WINDOWS_ROOT_ENV))
        .map(|(name, value)| vec![name, value])
        .collect::<Vec<_>>()
        .into();
    if let Some(loader) = host.linux_loader {
        identity["tool_loader"] = vec![loader, LINUX_LOADER_ARG].into();
        identity["stack_preprocess"] = STACK_PREPROCESS.to_vec().into();
        identity["stack_assemble"] = STACK_ASSEMBLE.to_vec().into();
    }
    if cfg!(target_os = "windows") {
        identity["stage_environment"] = WINDOWS_TEMP_VARS
            .iter()
            .map(|&name| vec![name, "{private_stage}"])
            .collect::<Vec<_>>()
            .into();
    }
    identity["compile"] = COMMON_CLANG
        .iter()
        .copied()
        .chain(["-target", target.name(), "-march", platform.march])
        .chain(C_FLAGS.iter().copied())
        .chain(PROGRAM_FLAGS.iter().copied())
        .collect::<Vec<_>>()
        .into();
    identity["harness"] = vec![format!("{MAIN_WITH_ARGS} {{"), HARNESS_FLAG.to_owned()].into();
    identity["import_library"] = std::iter::once(platform.link_machine)
        .chain(IMPORT_FLAGS.iter().copied())
        .collect::<Vec<_>>()
        .into();
    identity["link"] = std::iter::once(platform.link_machine)
        .chain(LINK_FLAGS.iter().copied())
        .collect::<Vec<_>>()
        .into();
    let bytes = to_canonical(&identity).map_err(|_| error())?;
    let recipe = WindowsRecipe {
        services: false,
        provider: None,
        platform,
        host,
        compiler_libraries,
        linker_libraries,
        tool_libraries,
    };
    Ok((recipe, tools, digest(DigestKind::Recipe, bytes.as_bytes())))
}

fn check_tools(recipe: &WindowsRecipe, tools: &ToolIdentities) -> Result<(), Diagnostics> {
    if recipe.host.linux_loader.is_some() {
        linux::require_empty_preload()?;
    }
    let changed = || {
        diagnostic(
            BUILD,
            "a Windows native tool or loaded library changed after recipe selection",
        )
    };
    if file_digest(Path::new(recipe.host.compiler))? != tools.cc.digest
        || file_digest(Path::new(recipe.host.linker))? != tools.linker.digest
    {
        return Err(changed());
    }
    for (path, expected) in &recipe.tool_libraries {
        if file_digest(path)? != *expected {
            return Err(changed());
        }
    }
    Ok(())
}

fn checked_run(
    recipe: &WindowsRecipe,
    command: &mut Command,
    directory: &Path,
    tool: &str,
    expected: &BTreeSet<PathBuf>,
    message: &str,
) -> Result<(), Diagnostics> {
    if cfg!(target_os = "windows") {
        // Native Clang preprocesses assembly through a temporary file. Use the same private
        // stage as its explicit inputs so no temp directory from the calling shell is needed.
        let stage = std::path::absolute(directory)
            .map_err(|_| diagnostic(IO, "could not locate the Windows native build stage"))?;
        command.envs(WINDOWS_TEMP_VARS.iter().map(|&name| (name, &stage)));
    }
    let output = run_output(command, directory, BUILD, message)?;
    if recipe.host.dependencies(tool, &output)? != *expected {
        return Err(diagnostic(
            BUILD,
            "the Windows native tool loaded a different set of libraries",
        ));
    }
    Ok(())
}

fn compiler_driver(recipe: &WindowsRecipe) -> Command {
    let mut compiler = recipe.host.command(recipe.host.compiler);
    compiler
        .args(COMMON_CLANG)
        .args(["-target", recipe.platform.target.name()])
        .arg(format!("-march={}", recipe.platform.march));
    compiler
}

fn compile(
    recipe: &WindowsRecipe,
    directory: &Path,
    name: &str,
    flags: &[&str],
    c: bool,
) -> Result<Vec<u8>, Diagnostics> {
    let mut compiler = compiler_driver(recipe);
    if c {
        compiler.args(C_FLAGS).args(flags);
        if recipe.provider.is_some() {
            compiler.args(provider::remap());
        }
    }
    let source_name = format!("{name}.{}", if c { "c" } else { "S" });
    let object_name = format!("{name}.obj");
    let report_name = format!("{name}.d");
    compiler.args([
        "-MD",
        "-MF",
        &report_name,
        "-MT",
        "program.o",
        "-c",
        &source_name,
        "-o",
        &object_name,
    ]);
    checked_run(
        recipe,
        &mut compiler,
        directory,
        recipe.host.compiler,
        &recipe.compiler_libraries,
        "Clang did not produce the selected Windows COFF object",
    )?;
    let report = fs::read(directory.join(report_name))
        .map_err(|_| diagnostic(IO, "could not read Windows compiler dependencies"))?;
    check_compile_inputs(&report, &source_name)?;
    fs::read(directory.join(object_name))
        .map_err(|_| diagnostic(IO, "could not read a Windows COFF object"))
}

fn compile_stack(recipe: &WindowsRecipe, directory: &Path) -> Result<(), Diagnostics> {
    if recipe.host.linux_loader.is_none() {
        return compile(recipe, directory, "stack", &[], false).map(drop);
    }
    // A combined .S compilation may launch a second Clang driver job. Under
    // an explicit ELF loader that would re-execute the loader as the compiler.
    // Run one integrated job per invocation under the measured loader.
    let mut preprocess = compiler_driver(recipe);
    preprocess.args(STACK_PREPROCESS);
    checked_run(
        recipe,
        &mut preprocess,
        directory,
        recipe.host.compiler,
        &recipe.compiler_libraries,
        "Clang did not preprocess the Windows stack probe",
    )?;
    let report = fs::read(directory.join("stack.d"))
        .map_err(|_| diagnostic(IO, "could not read Windows stack probe dependencies"))?;
    check_compile_inputs(&report, "stack.S")?;

    let mut assemble = compiler_driver(recipe);
    assemble.args(STACK_ASSEMBLE);
    checked_run(
        recipe,
        &mut assemble,
        directory,
        recipe.host.compiler,
        &recipe.compiler_libraries,
        "Clang did not assemble the Windows stack probe",
    )?;
    Ok(())
}

fn check_compile_inputs(report: &[u8], source: &str) -> Result<(), Diagnostics> {
    let error = || diagnostic(BUILD, "unrecognized or unmeasured Windows compiler input");
    let report = std::str::from_utf8(report)
        .map_err(|_| error())?
        .replace("\r\n", "\n")
        .replace("\\\n", "");
    let inputs = report
        .trim_end()
        .strip_prefix("program.o:")
        .ok_or_else(error)?;
    if inputs.contains([':', '\n', '\r', '$', '#']) {
        return Err(error());
    }
    let mut saw_source = false;
    for name in inputs.split_ascii_whitespace() {
        if name == source {
            saw_source = true;
            continue;
        }
        // Native Clang can use Windows separators in its Make dependency report.
        let name = name.replace("\\\\", "/").replace('\\', "/");
        if !HEADERS.iter().any(|(header, _)| *header == name)
            && !(source == "services.c" && services::service_header(&name)) {
            return Err(error());
        }
    }
    if !saw_source {
        return Err(error());
    }
    Ok(())
}

fn has_harness_entry(source: &str) -> bool {
    source
        .lines()
        .any(|line| line.strip_suffix(" {") == Some(MAIN_WITH_ARGS))
}

pub(super) fn build(
    c_source: &str,
    recipe: &WindowsRecipe,
    tools: &ToolIdentities,
    out_dir: &Path,
) -> Result<Artifact, Diagnostics> {
    check_tools(recipe, tools)?;
    let stage = Stage::new(out_dir)?;
    let path = &stage.0;
    fs::create_dir(path.join("include"))
        .map_err(|_| diagnostic(IO, "could not stage the Windows header directory"))?;
    for &(name, text) in HEADERS
        .iter()
        .chain(RUNTIME)
        .chain(std::iter::once(&("program.c", c_source)))
    {
        fs::write(path.join(name), text)
            .map_err(|_| diagnostic(IO, "could not stage a Windows native input"))?;
    }
    let object = compile(recipe, path, "program", PROGRAM_FLAGS, true)?;
    if recipe.provider.is_some() {
        pe::inspect_provider_object(&object, recipe.platform.machine)
    } else if recipe.services {
        pe::inspect_services_object(&object, recipe.platform.machine)
    } else {
        pe::inspect_object(&object, recipe.platform.machine)
    }.map_err(|message| diagnostic(CLOSURE, message))?;
    let runtime_flags = if recipe.services {
        &[services::RUNTIME_FLAG][..]
    } else if has_harness_entry(c_source) {
        &[HARNESS_FLAG][..]
    } else {
        &[]
    };
    compile(recipe, path, "runtime", runtime_flags, true)?;
    if recipe.provider.is_none() {
        compile_stack(recipe, path)?;
        stage_kernel32(recipe, path)?;
    }
    let mut linker = recipe.host.command(recipe.host.linker);
    linker.arg(recipe.platform.link_machine);
    if let Some(library) = &recipe.provider {
        services::stage(recipe, path)?;
        provider::stage(library, path)?;
        linker.args(provider::link_flags());
    } else if recipe.services {
        services::stage(recipe, path)?;
        linker.args(services::link_flags());
    } else {
        linker.args(LINK_FLAGS);
    }
    checked_run(
        recipe,
        &mut linker,
        path,
        recipe.host.linker,
        &recipe.linker_libraries,
        "LLD did not link the selected Windows executable",
    )?;
    let executable = path.join("program.exe");
    let bytes = fs::read(&executable)
        .map_err(|_| diagnostic(IO, "could not read the linked Windows executable"))?;
    if recipe.provider.is_some() {
        pe::inspect_provider(&bytes, recipe.platform.machine)
    } else if recipe.services {
        pe::inspect_services(&bytes, recipe.platform.machine)
    } else {
        pe::inspect(&bytes, recipe.platform.machine)
    }.map_err(|message| diagnostic(CLOSURE, message))?;
    publish(out_dir, executable, bytes, c_source)
}

fn stage_kernel32(recipe: &WindowsRecipe, path: &Path) -> Result<(), Diagnostics> {
    let mut linker = recipe.host.command(recipe.host.linker);
    linker.arg(recipe.platform.link_machine).args(IMPORT_FLAGS);
    checked_run(
        recipe,
        &mut linker,
        path,
        recipe.host.linker,
        &recipe.linker_libraries,
        "LLD did not produce the Kernel32 import library",
    )?;
    let import_lib = fs::read(path.join("kernel32.lib"))
        .map_err(|_| diagnostic(IO, "could not read the generated import library"))?;
    if !import_lib.starts_with(b"!<arch>\n") {
        return Err(diagnostic(
            BUILD,
            "the generated Windows import library is not a regular archive",
        ));
    }
    Ok(())
}

fn publish(out_dir: &Path, executable: PathBuf, bytes: Vec<u8>, c_source: &str) -> Result<Artifact, Diagnostics> {
    let hash = digest(DigestKind::Artifact, &bytes);
    let destination = out_dir.join(format!("program-{}.exe", hash.to_hex()));
    if fs::rename(executable, &destination).is_err()
        && !fs::read(&destination).is_ok_and(|existing| existing == bytes)
    {
        return Err(diagnostic(
            IO,
            "could not publish the generated Windows executable",
        ));
    }
    Ok(Artifact {
        path: destination,
        digest: hash,
        size: bytes.len() as u64,
        generated_c: super::generated_c_digest(c_source),
    })
}

#[cfg(test)]
mod input_tests;

#[cfg(test)]
mod tests {
    use super::*;
    use makoto_core::{
        Arg, Callee, ConstVal, Effect, FnId, Intrinsic, Operand, Site, Stmt, StmtKind, Ty,
    };
    use makoto_validate::build::{FnBuilder, ProgramBuilder};

    fn suite() -> (makoto_core::Program, [FnId; 2]) {
        let mut program = ProgramBuilder::new("windows_selectors");
        let print = program.intrinsic(Intrinsic::PrintStr);
        let statement = |kind| Stmt {
            kind,
            site: Site(0),
            span: makoto_base::Span::DUMMY,
        };
        let mut case = |name, message: &[u8]| {
            let mut function = FnBuilder::new("main", name, Ty::Unit);
            function.uses(Effect::Io);
            program.add_fn(function.finish(vec![
                statement(StmtKind::Call {
                    dst: None,
                    callee: Callee::Fn(print),
                    args: vec![Arg::Value(Operand::Const(ConstVal::Bytes(
                        message.to_vec(),
                    )))],
                    ghost_args: vec![],
                }),
                statement(StmtKind::Return { value: None }),
            ]))
        };
        let cases = [case("first", b"one"), case("second", b"two")];
        let main = FnBuilder::new("main", "main", Ty::Unit);
        let entry = program.add_fn(main.finish(vec![statement(StmtKind::Return { value: None })]));
        program.set_entry(entry);
        (program.finish(), cases)
    }

    #[test]
    fn windows_runtime_selects_the_emitted_entry_signature() {
        let (program, cases) = suite();
        let ordinary = crate::emit_c(&program, crate::Mode::Release).unwrap();
        let harness = crate::emit_test_suite(&program, &cases).unwrap();
        assert!(!has_harness_entry(&ordinary));
        assert!(has_harness_entry(&harness));
    }

    #[cfg(all(windows, any(target_arch = "aarch64", target_arch = "x86_64")))]
    #[test]
    #[ignore = "requires the Windows native LLVM tools"]
    fn windows_emitted_harness_dispatches_only_valid_selectors() {
        let target = Target::native().unwrap();
        let recipe = super::super::Recipe::for_target(target).unwrap();
        let stage = Stage::new(&std::env::temp_dir()).unwrap();
        let (program, cases) = suite();
        let source = crate::emit_test_suite(&program, &cases).unwrap();
        let artifact = super::super::build(&source, &recipe, &stage.0).unwrap();
        for (selector, status, stdout) in [
            ("0", 0, b"one".as_slice()),
            ("1", 0, b"two"),
            ("2", 2, b""),
            ("bad", 2, b""),
        ] {
            let output = Command::new(&artifact.path).arg(selector).output().unwrap();
            assert_eq!(output.status.code(), Some(status), "selector {selector}");
            assert_eq!(output.stdout, stdout, "selector {selector}");
            assert!(output.stderr.is_empty(), "selector {selector}");
        }
    }

    #[test]
    fn compiler_dependencies_are_exactly_staged_inputs() {
        let valid = b"program.o: program.c \\\r\n include\\stdio.h include\\\\stddef.h\r\n";
        assert!(check_compile_inputs(valid, "program.c").is_ok());
        for invalid in [
            b"program.o: program.c include/private.h".as_slice(),
            b"program.o: program.c C:\\Include\\stdio.h",
            b"program.o: program.c include/../stdio.h",
            b"program.o: include/stdio.h",
        ] {
            assert!(check_compile_inputs(invalid, "program.c").is_err());
        }
    }

    #[test]
    #[ignore = "requires the LLVM tools selected by the Windows recipes"]
    fn both_windows_images_are_reproducible_and_restrict_imports() {
        let source = "#include <stdio.h>\n#include <stdint.h>\n\
            int main(void) { volatile uint8_t scratch[8192];\n\
            for (size_t i = 0; i < sizeof scratch; ++i) scratch[i] = (uint8_t)i;\n\
            return scratch[8191] != 255 || fwrite(\"hello\", 1, 5, stdout) != 5; }\n";
        let denied =
            "extern int system(const char *);\nint main(void) { return system(\"true\"); }\n";
        for target in [Target::Arm64Windows, Target::X86_64Windows] {
            let recipe = super::super::Recipe::for_target(target).unwrap();
            let first = Stage::new(&std::env::temp_dir()).unwrap();
            let second = Stage::new(&std::env::temp_dir()).unwrap();
            let diagnostics = super::super::build(denied, &recipe, &first.0).unwrap_err();
            assert!(
                diagnostics.iter().any(|d| d.code == CLOSURE),
                "{diagnostics:?}"
            );
            assert!(fs::read_dir(&first.0).unwrap().next().is_none());
            let first = super::super::build(source, &recipe, &first.0).unwrap();
            let second = super::super::build(source, &recipe, &second.0).unwrap();
            assert_eq!(first.digest, second.digest);
            assert_eq!(
                fs::read(first.path).unwrap(),
                fs::read(second.path).unwrap()
            );
        }
    }
}
