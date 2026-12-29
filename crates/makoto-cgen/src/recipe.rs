//! Native build recipes (Kotowari 05 §7.3). Linux recipes produce static musl ELF images.
//!
//! Apple clang compiles a single generated unit. Apple's linker uses LC_MAIN and signs the
//! image ad hoc itself. There are no startup objects, response files or shell commands.
//! The SDK identity covers the generated prelude's transitive headers, SDK settings and
//! libSystem link stubs. The runtime loader and the running OS remain environment assumptions.
//!
//! For macOS releases the only allowed dynamic library is libSystem. The original
//! recipe admits only IMPORTS. The measured 0.2 runtime adds RUNTIME_IMPORTS, and the
//! static OpenSSL provider the names in macos-provider-imports.txt.

mod elf;
mod linux;
mod pe;
pub(crate) mod unix_provider;
pub(crate) mod windows;

#[doc(hidden)]
pub use unix_provider::unix_provider_inventory;

use crate::host_libraries::{compiled_units, Unit, UnitHeaders};
use makoto_base::{
    digest, from_canonical, to_canonical, Diagnostic, Diagnostics, Digest, DigestKind, Span,
};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

/// Static identity of the native recipe, available before probing the host toolchain.
// Unsupported hosts can still replay source proofs and describe the bootstrap recipe.
const DEFAULT_TARGET: Target = match Target::native() {
    Some(target) => target,
    None => Target::Arm64AppleMacos,
};
pub const RECIPE_ID: &str = DEFAULT_TARGET.recipe_id();
/// Opt-in native Windows recipe with a measured, statically linked provider.
pub const WINDOWS_CRYPTO_RECIPE_ID: &str = match DEFAULT_TARGET {
    Target::Arm64Windows => "cc-windows-arm64/3",
    Target::X86_64Windows => "cc-windows-x86_64/3",
    _ => "unavailable-windows-provider",
};
/// The macOS or Linux recipe with the provisioned static OpenSSL. `/2` keeps its meaning:
/// the embedded runtime and no library.
pub const UNIX_CRYPTO_RECIPE_ID: &str = match DEFAULT_TARGET {
    Target::Arm64AppleMacos => "cc-macos-arm64/3",
    Target::Arm64LinuxMusl => "cc-linux-arm64-musl/3",
    Target::X86_64LinuxMusl => "cc-linux-x86_64-musl/3",
    _ => "unavailable-unix-provider",
};
/// Embedded runtime recipes have independent identities from the runtime-free builds.
pub const SERVICES_RECIPE_ID: &str = match DEFAULT_TARGET {
    Target::Arm64LinuxMusl => "cc-linux-arm64-musl/2",
    Target::X86_64LinuxMusl => "cc-linux-x86_64-musl/2",
    Target::Arm64Windows => "cc-windows-arm64/2",
    Target::X86_64Windows => "cc-windows-x86_64/2",
    _ => "cc-macos-arm64/2",
};
pub const TARGET_NAME: &str = DEFAULT_TARGET.name();
const DEVELOPER: &str = "/Applications/Xcode.app/Contents/Developer";
const TOOLCHAIN: &str = "Toolchains/XcodeDefault.xctoolchain/usr";
const SDK: &str = "Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk";
const DEPLOYMENT: &str = "14.0";
// Xcode-local dynamic dependencies of ld and dyld_info. libtapi reads the SDK
// stubs and libcodedirectory supplies the ad-hoc signature. The remaining loaded
// libraries outside Xcode are OS components covered by the host trust assumption.
const TOOL_LIBRARIES: &[&str] = &[
    "libLTO.dylib",
    "libcodedirectory.dylib",
    "libswiftDemangle.dylib",
    "libtapi.dylib",
];
const HEADERS: &[&str] = &[
    "dispatch/dispatch.h",
    "limits.h",
    "stdbool.h",
    "stddef.h",
    "stdint.h",
    "stdio.h",
    "stdlib.h",
    "string.h",
];
const IMPORTS: &[&str] = &[
    "___srget",
    "___stderrp",
    "___stdinp",
    "___stdoutp",
    "_bzero",
    "_calloc",
    "_dispatch_apply_f",
    "_exit",
    "_ferror",
    "_fflush",
    "_fgetc",
    "_flockfile",
    "_fputs",
    "_free",
    "_funlockfile",
    "_fwrite",
    "_memcpy",
    "_memmove",
    "_memset",
];
// Additional libSystem calls used by the embedded host, networking and scheduler
// units on arm64. The linker dead-strips unused routines. No third-party archive
// is part of this recipe and no symbol from one is permitted as a dynamic import.
// Services lane: `_openat`, `_fstatat`, `_getegid` and `_strchr` for the open modes that
// follow no link and `os_file_stat` (D-206), `_strrchr` for `os_path_stat` and
// `os_unix_connect` (D-214), `_pipe`, `_pthread_once`, `_pthread_sigmask` and `_sigaction`
// for `os_signal_wait` (D-215).
const RUNTIME_IMPORTS: &[&str] = &[
    "___chkstk_darwin", "___error", "__tlv_bootstrap", "_abort", "_accept",
    "_arc4random_buf", "_bind", "_clock_gettime", "_close", "_closedir", "_connect",
    "_environ", "_fclose", "_fcntl", "_fdopendir", "_fileno", "_flock",
    "_freeaddrinfo", "_fstat", "_fstatat", "_fsync", "_getaddrinfo", "_getegid",
    "_geteuid", "_getsockname", "_getsockopt", "_kevent", "_kqueue", "_link",
    "_listen", "_malloc", "_memchr", "_mkdir", "_mmap", "_mprotect", "_munmap",
    "_nanosleep", "_open", "_openat", "_os_unfair_lock_lock",
    "_os_unfair_lock_trylock", "_os_unfair_lock_unlock", "_pipe", "_poll",
    "_posix_memalign", "_pread", "_pthread_attr_destroy", "_pthread_attr_init",
    "_pthread_attr_setdetachstate", "_pthread_attr_setstacksize",
    "_pthread_cond_signal", "_pthread_cond_wait", "_pthread_create",
    "_pthread_mutex_init", "_pthread_mutex_lock", "_pthread_mutex_unlock",
    "_pthread_once", "_pthread_sigmask", "_read", "_readdir", "_realloc", "_recv",
    "_sched_yield", "_send", "_setsockopt", "_shutdown", "_sigaction", "_snprintf",
    "_socket", "_strchr", "_strcmp", "_strlen", "_strncmp", "_strrchr", "_sysconf",
    "_tmpfile", "_unlink", "_write",
];
const RUNTIME_CC: &[&str] = &["-fno-gnu-inline-asm", "-fstack-check"];
const UNIT_CC: &[&str] = &["-MD", "-MF", "unit.d", "-MT", "program.o", "-c"];
const ENVIRONMENT: &[(&str, &str)] = &[
    ("LC_ALL", "C"),
    ("SOURCE_DATE_EPOCH", "0"),
    ("ZERO_AR_DATE", "1"),
];

// Paths in the hashed template are logical names. Only the substitutions below are legal.
const CC_ARGS: &[&str] = &[
    "--no-default-config",
    "-target",
    "arm64-apple-macos14.0",
    "-std=c11",
    "-O3",
    "-fwrapv",
    "-fno-strict-aliasing",
    "-Wall",
    "-Wextra",
    "-Werror",
    "-Wdate-time",
    "-Wno-infinite-recursion",
    "-fno-stack-check",
    "-fno-stack-protector",
    "-fno-builtin",
    "-fno-modules",
    "-fno-autolink",
    "-D_FORTIFY_SOURCE=0",
    "-g0",
    "-fdebug-compilation-dir=.",
    "-integrated-as",
    "-isysroot",
    "{sdk}",
    "-nostdinc",
    "-isystem",
    "{resource}/include",
    "-isystem",
    "{sdk}/usr/include",
];
const COMPILE: &[&str] = &[
    "-MD",
    "-MF",
    "compile.d",
    "-c",
    "program.c",
    "-o",
    "program.o",
];
const LINK: &[&str] = &[
    "-arch",
    "arm64",
    "-platform_version",
    "macos",
    DEPLOYMENT,
    "{sdk_version}",
    "-syslibroot",
    "{sdk}",
    "-Z",
    "-ignore_auto_link",
    "-e",
    "_main",
    "-exported_symbol",
    "_main",
    "-adhoc_codesign",
    "-reproducible",
    "-fatal_warnings",
    "-dependency_info",
    "link.d",
    "-o",
    "program",
    "program.o",
    "{sdk}/usr/lib/libSystem.tbd",
];
const INSPECT: &[&str] = &["-imports", "-linked_dylibs", "program"];
// The link of a checked host program: the linker and the settings of LINK, with the host
// runtime objects and the staged archives of the measured libraries as further inputs,
// which follow these arguments, and `libSystem.tbd` last. `-Z` leaves no search directory
// and `-ignore_auto_link` no library an object could ask for, so the linker opens what
// is named here and what `libSystem.tbd` reexports. The compiler runtime archive that
// the clang driver would add is not among them. `-fatal_warnings` is absent because an
// installed archive is built for the macOS it was installed on, which the linker reports
// for each member; `check_host_link_warnings` accepts that report and nothing else.
// `-S` leaves out the debug map: an archive member built with debug information would
// otherwise put the path of its staged archive, which names this process, in the output.
const HOST_LINK: &[&str] = &[
    "-arch",
    "arm64",
    "-platform_version",
    "macos",
    DEPLOYMENT,
    "{sdk_version}",
    "-syslibroot",
    "{sdk}",
    "-Z",
    "-ignore_auto_link",
    "-e",
    "_main",
    "-exported_symbol",
    "_main",
    "-adhoc_codesign",
    "-reproducible",
    "-dead_strip",
    "-S",
    "-dependency_info",
    "link.d",
    "-o",
    "program",
];
const HOST_INSPECT: &[&str] = &["-linked_dylibs", "program"];

/// C0710 — the locally selected native toolchain or SDK cannot supply the recipe.
const ENV: &str = "C0710";
/// C0711 — creating, reading, or publishing a native build file failed.
pub(crate) const IO: &str = "C0711";
/// C0712 — the compiler or linker failed, or a build input differs from the recipe.
pub(crate) const BUILD: &str = "C0712";
/// C0713 — the linked import inventory is missing, malformed, or outside the runtime set.
const CLOSURE: &str = "C0713";
/// C0721 — host effects requiring an unavailable runtime component.
/// The code `check_target` reports for a program; here for a host build.
const NO_HOST_RUNTIME: &str = crate::C_NO_HOST_RUNTIME;

pub(crate) fn diagnostic(code: &str, message: &str) -> Diagnostics {
    let mut errors = Diagnostics::new();
    errors.error(code, Span::DUMMY, message);
    errors
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Target {
    Arm64AppleMacos,
    Arm64LinuxMusl,
    X86_64LinuxMusl,
    Arm64Windows,
    X86_64Windows,
}

impl Target {
    pub const fn native() -> Option<Self> {
        if cfg!(all(target_os = "linux", target_arch = "aarch64")) {
            Some(Self::Arm64LinuxMusl)
        } else if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
            Some(Self::X86_64LinuxMusl)
        } else if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
            Some(Self::Arm64AppleMacos)
        } else if cfg!(all(windows, target_arch = "aarch64")) {
            Some(Self::Arm64Windows)
        } else if cfg!(all(windows, target_arch = "x86_64")) {
            Some(Self::X86_64Windows)
        } else {
            None
        }
    }

    pub const fn is_windows(self) -> bool {
        matches!(self, Self::Arm64Windows | Self::X86_64Windows)
    }

    pub const fn name(self) -> &'static str {
        match self {
            Self::Arm64AppleMacos => "arm64-apple-macos",
            Self::Arm64LinuxMusl => "aarch64-unknown-linux-musl",
            Self::X86_64LinuxMusl => "x86_64-unknown-linux-musl",
            Self::Arm64Windows => "aarch64-pc-windows-msvc",
            Self::X86_64Windows => "x86_64-pc-windows-msvc",
        }
    }

    pub const fn recipe_id(self) -> &'static str {
        match self {
            Self::Arm64AppleMacos => "cc-macos-arm64/1",
            Self::Arm64LinuxMusl => "cc-linux-arm64-musl/1",
            Self::X86_64LinuxMusl => "cc-linux-x86_64-musl/1",
            Self::Arm64Windows => "cc-windows-arm64/1",
            Self::X86_64Windows => "cc-windows-x86_64/1",
        }
    }
}

/// `version` is the native tool's version line, or the SDK's product version.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ToolIdentity {
    pub version: String,
    pub digest: Digest,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ToolIdentities {
    pub cc: ToolIdentity,
    pub linker: ToolIdentity,
    pub sdk: ToolIdentity,
    /// Identity of the recipe's linked image inspector.
    pub inspector: Digest,
}

/// Opaque verifier-selected recipe. Nothing in a package or Ofuda can supply executable
/// paths, flags, environment variables, include paths or linker arguments.
#[derive(Clone)]
pub struct Recipe {
    target: Target,
    digest: Digest,
    platform: PlatformRecipe,
}

#[derive(Clone)]
enum PlatformRecipe {
    Darwin(DarwinRecipe),
    Linux(linux::LinuxRecipe, ToolIdentities),
    Windows(windows::WindowsRecipe, ToolIdentities),
}

#[derive(Clone)]
struct DarwinRecipe {
    tools: ToolIdentities,
    resource: PathBuf,
    tool_libraries: BTreeMap<&'static str, Digest>,
    inputs: BTreeMap<PathBuf, Digest>,
    runtime: Option<Box<crate::HostLibraries>>,
}

impl std::fmt::Debug for Recipe {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Recipe")
            .field("id", &self.id())
            .field("digest", &self.digest)
            .field("tools", self.tools())
            .finish_non_exhaustive()
    }
}

/// The path locates the published bytes on this host. Independent rebuilds
/// compare those bytes and their digest across different output directories.
#[derive(Clone)]
pub struct Artifact {
    pub path: PathBuf,
    pub digest: Digest,
    pub size: u64,
    /// Digest of the program translation unit passed to the C compiler.
    pub generated_c: Digest,
}

impl std::fmt::Debug for Artifact {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Artifact")
            .field("digest", &self.digest)
            .field("size", &self.size)
            .finish_non_exhaustive()
    }
}

pub fn generated_c_digest(c_source: &str) -> Digest {
    digest(DigestKind::GeneratedC, c_source.as_bytes())
}

fn sdk() -> PathBuf {
    Path::new(DEVELOPER).join(SDK)
}

fn tool(name: &str) -> PathBuf {
    Path::new(DEVELOPER).join(TOOLCHAIN).join("bin").join(name)
}

fn tool_library(name: &str) -> PathBuf {
    Path::new(DEVELOPER).join(TOOLCHAIN).join("lib").join(name)
}

fn command(name: &str) -> Command {
    let mut cmd = Command::new(tool(name));
    cmd.env_clear().envs(ENVIRONMENT.iter().copied());
    cmd.current_dir("/").stdin(Stdio::null());
    cmd
}

fn file_digest(path: &Path) -> Result<Digest, Diagnostics> {
    fs::read(path)
        .map(|bytes| digest(DigestKind::Tool, &bytes))
        .map_err(|_| {
            diagnostic(
                ENV,
                "could not read a file in the selected native toolchain",
            )
        })
}

fn version(name: &str, arg: &str, prefix: &str) -> Result<ToolIdentity, Diagnostics> {
    let err = || diagnostic(ENV, "could not identify the selected Apple tool");
    let output = command(name).arg(arg).output().map_err(|_| err())?;
    let version = [output.stdout, output.stderr]
        .into_iter()
        .find_map(|bytes| {
            let text = std::str::from_utf8(&bytes).ok()?;
            text.lines()
                .find(|line| line.starts_with(prefix))
                .map(str::to_owned)
        });
    let version = version
        .filter(|line| !line.contains('/') && output.status.success())
        .ok_or_else(err)?;
    Ok(ToolIdentity {
        version,
        digest: file_digest(&tool(name))?,
    })
}

fn sdk_version() -> Result<String, Diagnostics> {
    // The stock macOS SDK publishes this product identity as an XML plist. The version
    // is also passed to -platform_version, so accept dotted decimal components only.
    let path = sdk().join("System/Library/CoreServices/SystemVersion.plist");
    let text =
        fs::read_to_string(path).map_err(|_| diagnostic(ENV, "missing macOS SDK identity"))?;
    text.split_once("<key>ProductVersion</key>")
        .and_then(|(_, rest)| rest.trim_start().strip_prefix("<string>"))
        .and_then(|rest| rest.split_once("</string>").map(|(v, _)| v))
        .filter(|v| {
            !v.is_empty()
                && v.split('.').count() <= 3
                && v.split('.')
                    .all(|p| !p.is_empty() && p.bytes().all(|b| b.is_ascii_digit()))
        })
        .map(str::to_owned)
        .ok_or_else(|| diagnostic(ENV, "unrecognized macOS SDK product version"))
}

fn resource_dir() -> Result<PathBuf, Diagnostics> {
    probe_resource_dir(command("clang"), &tool_library("clang"))
}

fn probe_resource_dir(mut clang: Command, parent: &Path) -> Result<PathBuf, Diagnostics> {
    let err = || diagnostic(ENV, "unrecognized Apple clang resource directory");
    // Xcode.app can be a symlink to a versioned installation. Keep the same
    // spelling as the recipe's explicit header roots when querying the driver.
    let output = clang
        .args(["--no-default-config", "-no-canonical-prefixes", "-print-resource-dir"])
        .output()
        .map_err(|_| err())?;
    let raw = std::str::from_utf8(&output.stdout)
        .map_err(|_| err())?
        .trim();
    let path = PathBuf::from(raw);
    if !output.status.success()
        || path.parent() != Some(parent)
        || !path.file_name().and_then(|s| s.to_str()).is_some_and(|s| {
            s.split('.')
                .all(|p| !p.is_empty() && p.bytes().all(|b| b.is_ascii_digit()))
        })
    {
        return Err(err());
    }
    Ok(path)
}

fn substitute(cmd: &mut Command, args: &[&str], resource: &Path, sdk_version: &str) {
    for &arg in args {
        if let Some(suffix) = arg.strip_prefix("{sdk}/") {
            cmd.arg(sdk().join(suffix));
        } else {
            match arg {
                "{sdk}" => cmd.arg(sdk()),
                "{sdk_version}" => cmd.arg(sdk_version),
                "{resource}/include" => cmd.arg(resource.join("include")),
                _ => cmd.arg(arg),
            };
        }
    }
}

/// Decode the single Make rule emitted by our compiler. Every permitted SDK/toolchain
/// path is below a fixed, space-free root. Refuse quoting, multiple rules and unfamiliar
/// depfile formats; none can silently introduce an additional input.
fn header_paths(bytes: &[u8]) -> Result<Vec<PathBuf>, Diagnostics> {
    let err = || diagnostic(BUILD, "unrecognized compiler dependency inventory");
    let text = std::str::from_utf8(bytes)
        .map_err(|_| err())?
        .replace("\\\n", "");
    let deps = text.trim_end().strip_prefix("program.o:").ok_or_else(err)?;
    if deps.contains(['\\', ':', '\n', '\r', '$', '#']) {
        return Err(err());
    }
    Ok(deps.split_ascii_whitespace().map(PathBuf::from).collect())
}

fn prelude_headers(resource: &Path) -> Result<Vec<PathBuf>, Diagnostics> {
    let err = || diagnostic(ENV, "could not inventory the generated prelude headers");
    let mut cmd = command("clang");
    substitute(&mut cmd, CC_ARGS, resource, "");
    let mut child = cmd
        .args(["-M", "-MT", "program.o", "-x", "c", "-"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .map_err(|_| err())?;
    let includes: String = HEADERS
        .iter()
        .map(|h| format!("#include <{h}>\n"))
        .collect();
    let write = child
        .stdin
        .take()
        .ok_or_else(err)?
        .write_all(includes.as_bytes());
    let output = child.wait_with_output().map_err(|_| err())?;
    if write.is_err() || !output.status.success() {
        return Err(err());
    }
    header_paths(&output.stdout)
}

/// The name of an SDK or compiler file in an identity: `sdk/…` below the SDK and
/// `resource/…` below the compiler's resource directory. Only plain components follow
/// the root, so a name never leaves it.
fn logical_name(path: &Path, resource: &Path) -> Result<String, Diagnostics> {
    let (prefix, relative) = path
        .strip_prefix(sdk())
        .map(|p| ("sdk", p))
        .or_else(|_| path.strip_prefix(resource).map(|p| ("resource", p)))
        .map_err(|_| diagnostic(ENV, "unexpected input in Apple prelude header search"))?;
    if relative
        .components()
        .any(|c| !matches!(c, std::path::Component::Normal(_)))
    {
        return Err(diagnostic(
            ENV,
            "invalid path in the native input inventory",
        ));
    }
    let name = relative
        .to_str()
        .ok_or_else(|| diagnostic(ENV, "invalid SDK file name"))?;
    Ok(format!("{prefix}/{name}"))
}

fn sdk_inputs(resource: &Path) -> Result<(BTreeMap<PathBuf, Digest>, Digest), Diagnostics> {
    let mut paths = prelude_headers(resource)?;
    paths.push(sdk().join("SDKSettings.json"));
    paths.push(sdk().join("System/Library/CoreServices/SystemVersion.plist"));
    paths.push(sdk().join("usr/lib/libSystem.tbd"));
    // The umbrella stub reexports these system link stubs. Link dependency_info below
    // enforces that every input the actual linker opens belongs to this inventory.
    let dir = fs::read_dir(sdk().join("usr/lib/system"))
        .map_err(|_| diagnostic(ENV, "could not inventory libSystem stubs"))?;
    for item in dir {
        let path = item
            .map_err(|_| diagnostic(ENV, "could not inventory libSystem stubs"))?
            .path();
        if path.extension().is_some_and(|e| e == "tbd") {
            paths.push(path);
        }
    }
    let mut inputs = BTreeMap::new();
    let mut logical = BTreeMap::new();
    for path in paths {
        if inputs.contains_key(&path) {
            continue;
        }
        let name = logical_name(&path, resource)?;
        let value = file_digest(&path)?;
        logical.insert(name, value.to_string());
        inputs.insert(path, value);
    }
    let mut object = from_canonical("{}").map_err(|_| diagnostic(ENV, "invalid SDK record"))?;
    for (key, value) in logical {
        object[key] = value.into();
    }
    let bytes = to_canonical(&object).map_err(|_| diagnostic(ENV, "invalid SDK identity"))?;
    Ok((inputs, digest(DigestKind::Tool, bytes.as_bytes())))
}

impl Recipe {
    /// Measure the toolchain for the selected recipe. The package CLI selects its native target.
    pub fn for_target(target: Target) -> Result<Self, Diagnostics> {
        if target.is_windows() {
            let (recipe, tools, digest) = windows::measure(target)?;
            return Ok(Self { target, digest, platform: PlatformRecipe::Windows(recipe, tools) });
        }
        if Some(target) != Target::native() {
            return Err(diagnostic(ENV, &format!("{} native tools are unavailable on this host", target.name())));
        }
        if target != Target::Arm64AppleMacos {
            let (recipe, tools, digest) = linux::measure(target)?;
            return Ok(Self { target, digest, platform: PlatformRecipe::Linux(recipe, tools) });
        }
        let resource = resource_dir()?;
        let (inputs, sdk_digest) = sdk_inputs(&resource)?;
        let tools = ToolIdentities {
            cc: version("clang", "--version", "Apple clang version ")?,
            linker: version("ld", "-v", "@(#)PROGRAM:ld PROJECT:")?,
            sdk: ToolIdentity {
                version: sdk_version()?,
                digest: sdk_digest,
            },
            inspector: file_digest(&tool("dyld_info"))?,
        };
        let err = || diagnostic(ENV, "invalid build recipe identity");
        let mut object = from_canonical("{}").map_err(|_| err())?;
        object["id"] = target.recipe_id().into();
        object["target"] = target.name().into();
        object["stage"] = "S0".into();
        object["environment"] = ENVIRONMENT
            .iter()
            .map(|(k, v)| vec![*k, *v])
            .collect::<Vec<_>>()
            .into();
        object["compile"] = CC_ARGS
            .iter()
            .chain(COMPILE)
            .copied()
            .collect::<Vec<_>>()
            .into();
        object["link"] = LINK.to_vec().into();
        object["inspect"] = INSPECT.to_vec().into();
        object["imports"] = IMPORTS.to_vec().into();
        object["sdk_root"] = SDK.into();
        object["toolchain"] = TOOLCHAIN.into();
        object["tools"] = vec![
            vec![
                "bin/clang".to_owned(),
                tools.cc.version.clone(),
                tools.cc.digest.to_string(),
            ],
            vec![
                "bin/ld".to_owned(),
                tools.linker.version.clone(),
                tools.linker.digest.to_string(),
            ],
            vec!["bin/dyld_info".to_owned(), tools.inspector.to_string()],
            vec![
                "MacOSX.sdk".to_owned(),
                tools.sdk.version.clone(),
                tools.sdk.digest.to_string(),
            ],
        ]
        .into();
        let mut tool_libraries = BTreeMap::new();
        for &name in TOOL_LIBRARIES {
            let identity = file_digest(&tool_library(name))?;
            object["tool_libraries"][name] = identity.to_string().into();
            tool_libraries.insert(name, identity);
        }
        let bytes = to_canonical(&object).map_err(|_| err())?;
        Ok(Recipe {
            target,
            digest: digest(DigestKind::Recipe, bytes.as_bytes()),
            platform: PlatformRecipe::Darwin(DarwinRecipe { tools, resource, tool_libraries, inputs, runtime: None }),
        })
    }

    pub fn target(&self) -> Target {
        self.target
    }

    pub fn digest(&self) -> Digest {
        self.digest
    }
    pub fn id(&self) -> &'static str {
        match &self.platform {
            PlatformRecipe::Darwin(DarwinRecipe { runtime: Some(runtime), .. })
            | PlatformRecipe::Linux(linux::LinuxRecipe { runtime: Some(runtime), .. }, _) => {
                if runtime.unix_provider().is_some() { UNIX_CRYPTO_RECIPE_ID } else { SERVICES_RECIPE_ID }
            }
            PlatformRecipe::Windows(r, _) if r.provider.is_some() => WINDOWS_CRYPTO_RECIPE_ID,
            PlatformRecipe::Windows(r, _) if r.services => windows::services::id(self.target),
            _ => self.target.recipe_id(),
        }
    }

    /// Extend the native recipe with the measured toolchain
    /// runtime. Its identity commits to all additional inputs and commands.
    /// Windows, macOS and Linux use a separate identity for the static provider.
    pub fn with_services_runtime(mut self, libraries: crate::HostLibraries) -> Result<Self, Diagnostics> {
        if let PlatformRecipe::Windows(recipe, _) = &mut self.platform {
            self.digest = windows::services::attach(recipe, self.digest, &libraries)?;
            return Ok(self);
        }
        if let PlatformRecipe::Linux(recipe, _) = &mut self.platform {
            self.digest = linux::attach_runtime(recipe, self.digest, libraries, true)?;
            return Ok(self);
        }
        let PlatformRecipe::Darwin(ref mut darwin) = self.platform else {
            return Err(diagnostic(NO_HOST_RUNTIME, "the embedded services release recipe requires a supported native target"));
        };
        const REFUSAL: &str = "the services release requires exactly the embedded runtime, without installed libraries";
        if darwin.runtime.is_some() {
            return Err(diagnostic(BUILD, REFUSAL));
        }
        let provider = unix_provider::admitted(&libraries, self.target, true, REFUSAL)?.copied();
        self.digest = Self::darwin_services_identity(self.digest, &libraries, provider)?;
        darwin.runtime = Some(Box::new(libraries));
        Ok(self)
    }

    /// The identity of the macOS recipe `base` extended with the runtime of `libraries`.
    /// Without a provider this is the `/2` record, unchanged by the existence of `/3`.
    fn darwin_services_identity(
        base: Digest, libraries: &crate::HostLibraries, provider: Option<unix_provider::UnixProvider>,
    ) -> Result<Digest, Diagnostics> {
        let headers = libraries.runtime_headers().ok_or_else(|| diagnostic(BUILD, "missing services runtime header inventory"))?;
        let units = compiled_units(libraries.needs());
        let mut record = from_canonical("{}").map_err(|_| diagnostic(ENV, "invalid services recipe identity"))?;
        record["id"] = SERVICES_RECIPE_ID.into();
        record["base"] = base.to_string().into();
        record["headers"] = headers.to_string().into();
        record["components"] = libraries.runtime_components().into_iter()
            .map(|(name, value)| vec![name.to_string(), value.to_string()]).collect::<Vec<_>>().into();
        record["program"] = CC_ARGS.iter().chain(&["-fstack-check"]).chain(COMPILE).copied().collect::<Vec<_>>().into();
        record["units"] = units.iter().map(|unit| {
            let mut args: Vec<String> = CC_ARGS.iter().chain(RUNTIME_CC).map(|s| s.to_string()).collect();
            args.extend(unit.defines.iter().map(|define| format!("-D{define}")));
            args.extend(unit.includes.iter().flat_map(|library| ["-I".to_owned(), format!("host-libs/{library}/include")]));
            args.extend(UNIT_CC.iter().map(|s| s.to_string()));
            args.extend([unit.source.into(), "-o".into(), format!("../{}", unit.object)]);
            args
        }).collect::<Vec<_>>().into();
        let archives: Vec<_> = libraries.linked_archives().iter().map(|path| path.display().to_string()).collect();
        let mut link = HOST_LINK.to_vec();
        link.extend(["-fatal_warnings", "program.o"]);
        link.extend(units.iter().map(|unit| unit.object));
        link.extend(archives.iter().map(String::as_str));
        link.push("{sdk}/usr/lib/libSystem.tbd");
        record["link"] = link.into();
        record["imports"] = RUNTIME_IMPORTS.to_vec().into();
        if let Some(provider) = provider {
            record["id"] = UNIX_CRYPTO_RECIPE_ID.into();
            record["provider"] = provider.lock.to_string().into();
            record["provider_imports"] = unix_provider::imports().into();
        }
        let bytes = to_canonical(&record).map_err(|_| diagnostic(ENV, "invalid services recipe identity"))?;
        Ok(digest(DigestKind::Recipe, bytes.as_bytes()))
    }
    pub fn tools(&self) -> &ToolIdentities {
        match &self.platform {
            PlatformRecipe::Darwin(recipe) => &recipe.tools,
            PlatformRecipe::Linux(_, tools) | PlatformRecipe::Windows(_, tools) => tools,
        }
    }

    fn darwin(&self) -> Result<&DarwinRecipe, Diagnostics> {
        match &self.platform {
            PlatformRecipe::Darwin(recipe) => Ok(recipe),
            PlatformRecipe::Linux(..) => Err(diagnostic(ENV, "checked builds using external host libraries require the macOS recipe")),
            PlatformRecipe::Windows(..) => Err(diagnostic(NO_HOST_RUNTIME, "Windows services cannot use the Darwin runtime")),
        }
    }
}

// Private directory below the final destination so that rename is a single filesystem
// operation. A stale or simultaneous stage is never reopened.
static NEXT_STAGE: AtomicU64 = AtomicU64::new(0);
struct Stage(PathBuf);

impl Stage {
    fn new(parent: &Path) -> Result<Self, Diagnostics> {
        fs::create_dir_all(parent)
            .map_err(|_| diagnostic(IO, "could not create artifact directory"))?;
        loop {
            let seq = NEXT_STAGE.fetch_add(1, Ordering::Relaxed);
            let path = parent.join(format!(".makoto-stage-{}-{seq}", std::process::id()));
            #[cfg(not(unix))]
            let builder = fs::DirBuilder::new();
            #[cfg(unix)]
            let builder = {
                use std::os::unix::fs::DirBuilderExt;
                let mut builder = fs::DirBuilder::new();
                builder.mode(0o700);
                builder
            };
            match builder.create(&path) {
                Ok(()) => return Ok(Self(path)),
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(_) => {
                    return Err(diagnostic(
                        IO,
                        "could not create private native build stage",
                    ))
                }
            }
        }
    }
}

impl Drop for Stage {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn run(cmd: &mut Command, cwd: &Path, code: &str, message: &str) -> Result<Vec<u8>, Diagnostics> {
    run_output(cmd, cwd, code, message).map(|output| output.stdout)
}

/// As `run`, with what a successful command wrote to its standard error.
fn run_output(cmd: &mut Command, cwd: &Path, code: &str, message: &str) -> Result<std::process::Output, Diagnostics> {
    let output = cmd
        .current_dir(cwd)
        .output()
        .map_err(|_| diagnostic(code, message))?;
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        let mut errors = Diagnostics::new();
        errors.push(
            Diagnostic::error(code, Span::DUMMY, message).with_note(format!(
                "{}\n{}",
                output.status,
                stderr.trim()
            )),
        );
        return Err(errors);
    }
    Ok(output)
}

fn check_inputs(
    inputs: &BTreeMap<PathBuf, Digest>,
    paths: BTreeSet<PathBuf>,
) -> Result<(), Diagnostics> {
    for path in paths {
        let expected = inputs.get(&path).ok_or_else(|| {
            diagnostic(
                BUILD,
                "an input to the native build is outside the selected recipe",
            )
        })?;
        if &file_digest(&path)? != expected {
            return Err(diagnostic(
                BUILD,
                "a native input changed after the recipe was selected",
            ));
        }
    }
    Ok(())
}

// Apple's ld dependency_info format consists of an opcode byte and a NUL-terminated
// string per record. The 0x10 entries are successfully opened inputs. Missing candidates
// (0x11) and outputs (0x40) are not inputs. `staged` are the inputs the build itself put
// in its stage, by canonical path: the linker must have opened each of them, and the
// result is every other input it opened.
fn link_inputs(bytes: &[u8], staged: &BTreeSet<PathBuf>) -> Result<BTreeSet<PathBuf>, Diagnostics> {
    let err = || diagnostic(BUILD, "unrecognized linker dependency inventory");
    let mut rest = bytes;
    let mut paths = BTreeSet::new();
    let mut opened = BTreeSet::new();
    let mut saw_version = false;
    while let Some((&op, data)) = rest.split_first() {
        let end = data.iter().position(|b| *b == 0).ok_or_else(err)?;
        let name = std::str::from_utf8(&data[..end]).map_err(|_| err())?;
        rest = &data[end + 1..];
        match op {
            0x00 if !saw_version && name.starts_with("@(#)PROGRAM:ld PROJECT:") => {
                saw_version = true
            }
            0x10 => match staged.get(Path::new(name)) {
                Some(input) => {
                    opened.insert(input);
                }
                None => {
                    paths.insert(PathBuf::from(name));
                }
            },
            0x11 | 0x40 => {}
            _ => return Err(err()),
        }
    }
    if !saw_version || opened.len() != staged.len() || !paths.contains(&sdk().join("usr/lib/libSystem.tbd")) {
        return Err(err());
    }
    Ok(paths)
}

fn check_imports(bytes: &[u8]) -> Result<(), Diagnostics> {
    check_linked_imports(bytes, &[])
}

/// Xcode 16 and 27 pad the attributes column differently. Accept only the
/// two known headings and leave the library, attribute and import rows intact.
fn dylib_rows(bytes: &[u8]) -> Result<impl Iterator<Item = &str>, Diagnostics> {
    let err = || diagnostic(CLOSURE, "unrecognized linked library inventory header");
    let mut lines = std::str::from_utf8(bytes).map_err(|_| err())?.lines().map(str::trim);
    if lines.next() != Some("program [arm64]:")
        || lines.next() != Some("-linked_dylibs:")
        || !matches!(lines.next(), Some("attributes     load path" | "attributes       load path"))
    {
        return Err(err());
    }
    Ok(lines)
}

fn check_linked_imports(bytes: &[u8], additional: &[&str]) -> Result<(), Diagnostics> {
    let err = || diagnostic(CLOSURE, "unrecognized linked import inventory");
    let mut lines = dylib_rows(bytes)?;
    if lines.next() != Some("/usr/lib/libSystem.B.dylib") || lines.next() != Some("-imports:") {
        return Err(err());
    }
    for line in lines {
        let fields: Vec<_> = line.split_ascii_whitespace().collect();
        let [offset, name, "(from", "libSystem)"] = fields.as_slice() else {
            return Err(err());
        };
        if !offset
            .strip_prefix("0x")
            .is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_hexdigit()))
        {
            return Err(err());
        }
        if !IMPORTS.contains(name) && !additional.contains(name) {
            return Err(diagnostic(
                CLOSURE,
                &format!("native artifact imports disallowed symbol {name}"),
            ));
        }
    }
    Ok(())
}

// This entry point consumes regenerated C. Permit just the emitter's preprocessing
// surface before invoking clang: fixed literal includes, ASCII text, octal byte
// escapes and the multiplication and bulk memory builtins. In particular a supplied
// string cannot introduce extra compiler inputs using a directive, pragma or asm.
fn check_translation_unit(source: &str) -> Result<(), Diagnostics> {
    let error = || diagnostic(BUILD, "unsupported compiler input in generated C");
    if !source.is_ascii() || source.contains("??") || source.contains("%:") {
        return Err(error());
    }
    // Only the byte-identical compiler-owned preludes at the start of an
    // emitted unit may use target macros, intrinsics or dispatch declarations.
    // Screen all other code, including arbitrary input passed to build().
    let source = if let Some(rest) = source
        .strip_prefix(crate::emit::HEADER)
        .and_then(|s| s.strip_prefix('\n'))
    {
        let mut rest = rest;
        // Each optional prelude occupies a newline-separated slot in emit_c.
        rest = rest.strip_prefix(include_str!("utf8.c")).unwrap_or(rest);
        rest = rest.strip_prefix('\n').unwrap_or(rest);
        if let Some(after_crc) = rest.strip_prefix(include_str!("crc64.c")) {
            rest = after_crc
                .strip_prefix(include_str!("copy_crc.c"))
                .unwrap_or(after_crc);
        }
        rest = rest.strip_prefix(include_str!("crc16.c")).unwrap_or(rest);
        rest = rest.strip_prefix(include_str!("sha256.c")).unwrap_or(rest);
        rest = rest.strip_prefix(include_str!("unroll.h")).unwrap_or(rest);
        rest = rest.strip_prefix(crate::integer::PRODUCT_PRELUDE).unwrap_or(rest);
        rest = rest.strip_prefix(crate::integer::SUM_PRELUDE).unwrap_or(rest);
        rest = rest.strip_prefix(crate::emit::OWNED_STDIN).unwrap_or(rest);
        rest = rest.strip_prefix(crate::emit::LOCAL_DECLARATIONS).unwrap_or(rest);
        // [0.2] The 128-bit typedefs and the atomic operations, in the order
        // `translation_unit_with` emits them, each in the same slot.
        rest = rest.strip_prefix(crate::int128::PRELUDE).unwrap_or(rest);
        rest = rest.strip_prefix(crate::bigint::SHARED).unwrap_or(rest);
        rest = rest.strip_prefix(crate::bigint::PRELUDE).unwrap_or(rest);
        rest = rest.strip_prefix(crate::tasks::ATOMIC_PRELUDE).unwrap_or(rest);
        rest = rest.strip_prefix(crate::emit::CLEAR_REGISTERS_GUARD).unwrap_or(rest);
        rest = rest.strip_prefix('\n').unwrap_or(rest);
        let rest = rest
            .strip_prefix(crate::parallel_loops::INTERLEAVE_TARGET)
            .unwrap_or(rest);
        rest.strip_prefix(include_str!("parallel.c"))
            .unwrap_or(rest)
    } else {
        source
    };
    for line in source.lines() {
        if line.contains('#')
            && !line
                .trim()
                .strip_prefix("#include <")
                .and_then(|s| s.strip_suffix('>'))
                .is_some_and(|h| HEADERS.contains(&h))
        {
            return Err(error());
        }
    }
    let bytes = source.as_bytes();
    for (i, &b) in bytes.iter().enumerate() {
        if b == b'\\'
            && !bytes
                .get(i + 1..)
                .and_then(|s| s.get(..3))
                .is_some_and(|s| s.iter().all(|c| matches!(c, b'0'..=b'7')))
        {
            return Err(error());
        }
        if b.is_ascii_control() && !matches!(b, b'\n' | b'\t') {
            return Err(error());
        }
    }
    // Only these exact declaration prefixes use an attribute in generated executables.
    // Continue screening the result type, name, parameters and body as usual.
    for word in source.lines().flat_map(|line| {
        line.strip_prefix(crate::emit::INLINE_ALWAYS)
            .or_else(|| line.strip_prefix(crate::emit::CLEAR_REGISTERS))
            .unwrap_or(line)
            .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
    }) {
        if matches!(word, "asm" | "_Pragma")
            || (word.starts_with("__")
                && !matches!(
                    word,
                    "__builtin_mul_overflow"
                        | "__builtin_memcpy"
                        | "__builtin_memmove"
                        | "__builtin_memset"
                        | "__FILE__"
                ))
        {
            return Err(error());
        }
    }
    Ok(())
}

/// Compile C produced by `emit_c`, check the linked loader imports and publish its bytes
/// atomically. The returned path is content-addressed so concurrent callers keep their
/// own artifacts. A failed compile, link or import check publishes nothing.
pub fn build(c_source: &str, recipe: &Recipe, out_dir: &Path) -> Result<Artifact, Diagnostics> {
    check_translation_unit(c_source)?;
    let recipe = match &recipe.platform {
        PlatformRecipe::Linux(linux, tools) => return linux::build(c_source, linux, tools, out_dir),
        PlatformRecipe::Windows(recipe, tools) => return windows::build(c_source, recipe, tools, out_dir),
        PlatformRecipe::Darwin(recipe) => recipe,
    };
    if let Some(libraries) = &recipe.runtime {
        return compile_host(c_source, libraries.needs(), true, recipe, libraries, out_dir, None);
    }
    check_tools(recipe)?;
    let stage = Stage::new(out_dir)?;
    compile_program(&stage, c_source, recipe, false)?;

    let mut linker = command("ld");
    substitute(
        &mut linker,
        LINK,
        &recipe.resource,
        &recipe.tools.sdk.version,
    );
    run(
        &mut linker,
        &stage.0,
        BUILD,
        "Apple ld did not link the generated object",
    )?;
    let depfile = fs::read(stage.0.join("link.d"))
        .map_err(|_| diagnostic(IO, "could not read linker dependency inventory"))?;
    let object = stage
        .0
        .join("program.o")
        .canonicalize()
        .map_err(|_| diagnostic(IO, "could not locate generated object"))?;
    check_inputs(&recipe.inputs, link_inputs(&depfile, &BTreeSet::from([object]))?)?;

    let report = run(
        command("dyld_info").args(INSPECT),
        &stage.0,
        CLOSURE,
        "could not inspect linked import inventory",
    )?;
    check_imports(&report)?;
    publish(&stage, out_dir, c_source)
}

/// Refuse a native tool, or a library a tool loads, that changed since the recipe was
/// selected. Every build starts here.
fn check_tools(recipe: &DarwinRecipe) -> Result<(), Diagnostics> {
    for (name, expected) in [
        ("clang", recipe.tools.cc.digest),
        ("ld", recipe.tools.linker.digest),
        ("dyld_info", recipe.tools.inspector),
    ] {
        if file_digest(&tool(name))? != expected {
            return Err(diagnostic(
                BUILD,
                "a native tool changed after the recipe was selected",
            ));
        }
    }
    for (&name, &expected) in &recipe.tool_libraries {
        if file_digest(&tool_library(name))? != expected {
            return Err(diagnostic(
                BUILD,
                "a native tool library changed after the recipe was selected",
            ));
        }
    }
    Ok(())
}

/// Optional instrumentation of a checked test suite. Release builds never take this
/// argument. Only compiler runtimes from the selected Xcode toolchain are permitted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sanitizer {
    Address,
    Thread,
}

impl Sanitizer {
    fn library(self) -> &'static str {
        match self {
            Self::Address => "libclang_rt.asan_osx_dynamic.dylib",
            Self::Thread => "libclang_rt.tsan_osx_dynamic.dylib",
        }
    }

    fn instrument(self, cc: &mut Command) {
        cc.args(["-O1", "-fno-omit-frame-pointer", "-fno-sanitize-ignorelist"]);
        cc.arg(match self {
            Self::Address => "-fsanitize=address",
            Self::Thread => "-fsanitize=thread",
        });
    }
}

/// Compile the generated unit in `stage` under the recipe, and require that it read the
/// recipe's prelude headers and nothing else. With `probes` the unit is compiled with
/// stack probes, as the host runtime's units are (see [`unit_compiler`]): it runs on
/// task stacks.
fn compile_program(stage: &Stage, c_source: &str, recipe: &DarwinRecipe, probes: bool) -> Result<(), Diagnostics> {
    compile_generated(stage, c_source, recipe, probes, None)
}

fn compile_generated(stage: &Stage, c_source: &str, recipe: &DarwinRecipe, probes: bool, sanitizer: Option<Sanitizer>) -> Result<(), Diagnostics> {
    compile_unit_c(stage, c_source, recipe, probes, sanitizer, false)
}

/// Observations from an additional compile of the program unit. The object is
/// discarded without linking. This report is never input to an artifact or proof.
pub struct CompilerRemarks {
    pub stack_usage: String,
    pub optimizations: String,
}

/// Use the recipe's measured compiler, flags and header checks in a separate
/// stage. Require exactly the translation unit that produced the built artifact.
pub fn performance_remarks(
    program: &makoto_core::Program, runtime: &crate::Runtime, mode: crate::Mode, recipe: &Recipe,
    expected_c: Digest, parent: &Path,
) -> Result<Option<CompilerRemarks>, Diagnostics> {
    let PlatformRecipe::Darwin(darwin) = &recipe.platform else { return Ok(None) };
    let release = mode == crate::Mode::Release;
    let tune = if release { crate::target::Target::from_recipe(Some(recipe.target())) } else { crate::target::Target::Portable };
    let c = crate::emit_c_with_runtime_for_target(program, mode, runtime, tune)?;
    if generated_c_digest(&c) != expected_c {
        return Err(diagnostic(BUILD, "performance report source differs from the built translation unit"));
    }
    check_translation_unit(&c)?;
    check_tools(darwin)?;
    let probes = crate::HostNeeds::of_program(program).runtime() && (release || crate::profile::uses_02(program));
    let stage = Stage::new(parent)?;
    compile_unit_c(&stage, &c, darwin, probes, None, true)?;
    let read = |file: &str| fs::read_to_string(stage.0.join(file))
        .map_err(|_| diagnostic(IO, "could not read compiler performance records"));
    Ok(Some(CompilerRemarks { stack_usage: read("program.su")?, optimizations: read("program.opt.yaml")? }))
}

fn compile_unit_c(
    stage: &Stage, c_source: &str, recipe: &DarwinRecipe, probes: bool,
    sanitizer: Option<Sanitizer>, remarks: bool,
) -> Result<(), Diagnostics> {
    fs::write(stage.0.join("program.c"), c_source)
        .map_err(|_| diagnostic(IO, "could not write generated C in the build stage"))?;
    let mut cc = command("clang");
    substitute(
        &mut cc,
        CC_ARGS,
        &recipe.resource,
        &recipe.tools.sdk.version,
    );
    if probes {
        cc.arg("-fstack-check");
    }
    if let Some(san) = sanitizer {
        san.instrument(&mut cc);
    }
    if remarks {
        cc.args([
            "-fstack-usage", "-fsave-optimization-record=yaml",
            "-foptimization-record-passes=^(inline|loop-vectorize|loop-unroll|slp-vectorizer)$",
        ]);
    }
    cc.args(COMPILE);
    run(
        &mut cc,
        &stage.0,
        BUILD,
        "Apple clang did not compile the generated C",
    )?;

    let depfile = fs::read(stage.0.join("compile.d"))
        .map_err(|_| diagnostic(IO, "could not read compiler dependency inventory"))?;
    let mut headers: BTreeSet<_> = header_paths(&depfile)?.into_iter().collect();
    if !headers.remove(Path::new("program.c")) {
        return Err(diagnostic(
            BUILD,
            "missing generated translation unit in compiler inventory",
        ));
    }
    check_inputs(&recipe.inputs, headers)
}

fn publish(stage: &Stage, out_dir: &Path, c_source: &str) -> Result<Artifact, Diagnostics> {
    let path = stage.0.join("program");
    let bytes = fs::read(&path).map_err(|_| diagnostic(IO, "could not read generated artifact"))?;
    let digest = digest(DigestKind::Artifact, &bytes);
    let size = bytes.len() as u64;
    let destination = out_dir.join(format!("program-{}", digest.to_hex()));
    fs::rename(path, &destination)
        .map_err(|_| diagnostic(IO, "could not publish generated artifact"))?;
    Ok(Artifact {
        path: destination,
        digest,
        size,
        generated_c: generated_c_digest(c_source),
    })
}

/// Stage one unit of the host runtime in the empty directory `dir`: its source, the
/// runtime's own headers, and verified copies of the headers of the libraries it is
/// compiled against. Returns the compiler invocation of the unit up to its output
/// arguments: the recipe's compile arguments, stack probes, the unit's definitions, and
/// the staged `include` directories.
///
/// The inventory of a unit and its compilation both start here, each in a directory of
/// its own, so both search the same directories and find the same files in them,
/// whatever else a program links. Inline assembly is refused: an assembler directive
/// can read a file (`.incbin`) that no dependency report names; the one assembly source
/// of the runtime, its context switch, is this crate's own text.
///
/// Runtime code runs on task stacks, whose guard page is one page: `-fstack-check`
/// turns the recipe's `-fno-stack-check` back into probes (`___chkstk_darwin`, in
/// `libSystem`) so that a frame larger than a page cannot step over the guard.
fn unit_compiler(dir: &Path, unit: &Unit, recipe: &DarwinRecipe, libraries: &crate::HostLibraries) -> Result<Command, Diagnostics> {
    fs::create_dir(dir)
        .and_then(|()| fs::write(dir.join(unit.source), unit.text))
        .and_then(|()| unit.headers.iter().try_for_each(|(name, text)| fs::write(dir.join(name), text)))
        .map_err(|_| diagnostic(IO, "could not stage a host runtime source"))?;
    let staged = libraries.stage_headers(unit, dir)?;
    let mut cc = command("clang");
    substitute(&mut cc, CC_ARGS, &recipe.resource, &recipe.tools.sdk.version);
    cc.args(RUNTIME_CC);
    for define in unit.defines {
        cc.arg(format!("-D{define}"));
    }
    for &library in unit.includes {
        let directory = staged
            .get(library)
            .ok_or_else(|| diagnostic(BUILD, "a host library of the checked host build was not staged"))?;
        cc.arg("-I").arg(directory.join("include"));
    }
    Ok(cc)
}

/// The name of a staged copy of a measured library header in a unit's dependency
/// report: a relative path below `host-libs`, as the including text spells it. A unit's
/// directory holds nothing else there, and only plain components are accepted, so the
/// path cannot leave it.
fn staged_header(path: &Path) -> Option<String> {
    let plain = |name: &str| !name.is_empty() && name.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-'));
    let mut names = Vec::new();
    for component in path.components() {
        match component {
            std::path::Component::Normal(name) => names.push(name.to_str().filter(|name| plain(name))?),
            _ => return None,
        }
    }
    (names.len() > 1 && names[0] == "host-libs").then(|| names.join("/"))
}

/// One of the runtime's own headers, staged beside the unit's source by its plain name.
fn own_header(path: &Path, unit: &Unit) -> bool {
    unit.headers.iter().any(|(name, _)| path == Path::new(name))
}

fn outside_host_inputs(path: &Path) -> Diagnostics {
    diagnostic(
        BUILD,
        &format!(
            "the checked host build read {}, which is outside the measured host libraries and the header inventory of the host runtime",
            path.display()
        ),
    )
}

/// Inventory, for each of `units`, the SDK and compiler headers it reads: the compiler's
/// own dependency report for the unit, compiled as `unit_compiler` has it, in a scratch
/// stage that holds verified copies of the measured library headers and nothing else.
/// A header anywhere else is refused.
///
/// The tools are not digested again here. A build is what relies on the inventory, and
/// it checks the tools first and then every header its own compile reads: a header the
/// inventory lacks stops that build, and one it holds needlessly is only bound.
pub(crate) fn inventory_units(units: &[&Unit], libraries: &crate::HostLibraries, recipe: &Recipe) -> Result<Vec<UnitHeaders>, Diagnostics> {
    if let PlatformRecipe::Linux(linux, tools) = &recipe.platform {
        return linux::inventory_units(units, libraries, linux, tools);
    }
    let recipe = recipe.darwin()?;
    let stage = Stage::new(&std::env::temp_dir())?;
    let mut inventories = Vec::new();
    for (index, unit) in units.iter().enumerate() {
        let dir = stage.0.join(format!("unit-{index}"));
        let mut cc = unit_compiler(&dir, unit, recipe, libraries)?;
        cc.args(["-M", "-MT", "program.o", unit.source]);
        let report = run(&mut cc, &dir, ENV, "could not inventory the headers of the checked host runtime")?;
        let mut headers = UnitHeaders::default();
        let mut saw_source = false;
        for path in header_paths(&report)? {
            if path.is_relative() {
                if path == Path::new(unit.source) {
                    saw_source = true;
                } else if !own_header(&path, unit) {
                    headers.staged.insert(staged_header(&path).ok_or_else(|| outside_host_inputs(&path))?);
                }
                continue;
            }
            let name = logical_name(&path, &recipe.resource).map_err(|_| outside_host_inputs(&path))?;
            let value = file_digest(&path)?;
            headers.logical.insert(name, value);
            headers.files.insert(path, value);
        }
        if !saw_source {
            return Err(diagnostic(BUILD, "missing host runtime source in compiler inventory"));
        }
        inventories.push(headers);
    }
    Ok(inventories)
}

/// Require that a unit's compile read its own source and exactly what the unit's
/// inventory names: the staged copies of measured library headers under the inventoried
/// names, and the SDK and compiler headers, whose bytes are still the inventoried ones.
/// Any other path, any changed header and any inventoried header the compile did not
/// read stops the build: a header can choose its text by whether another one exists
/// (`__has_include`), so a header that is gone is a changed input too.
fn check_unit_headers(paths: Vec<PathBuf>, unit: &Unit, measured: &UnitHeaders) -> Result<(), Diagnostics> {
    let mut saw_source = false;
    let mut read = BTreeSet::new();
    let mut staged = BTreeSet::new();
    for path in paths {
        if path.is_relative() {
            if path == Path::new(unit.source) {
                saw_source = true;
                continue;
            }
            if own_header(&path, unit) {
                continue;
            }
            match staged_header(&path).filter(|name| measured.staged.contains(name)) {
                Some(name) => staged.insert(name),
                None => return Err(outside_host_inputs(&path)),
            };
            continue;
        }
        let expected = measured.files.get(&path).ok_or_else(|| outside_host_inputs(&path))?;
        if file_digest(&path)? != *expected {
            return Err(diagnostic(
                BUILD,
                &format!("{}, a header of the host runtime, changed after it was measured", path.display()),
            ));
        }
        read.insert(path);
    }
    if !saw_source {
        return Err(diagnostic(BUILD, "missing checked host source in compiler inventory"));
    }
    let unread = measured
        .files
        .keys()
        .filter(|path| !read.contains(*path))
        .map(|path| path.display().to_string())
        .chain(measured.staged.difference(&staged).cloned())
        .next();
    if let Some(unread) = unread {
        return Err(diagnostic(BUILD, &format!("the checked host build did not read {unread}, a header of the inventory of the host runtime")));
    }
    Ok(())
}

/// Compile one unit of the host runtime in a directory of its own below `stage`, write
/// its object into `stage`, and require of what the compiler read what
/// `check_unit_headers` states.
fn compile_unit(stage: &Stage, unit: &Unit, recipe: &DarwinRecipe, libraries: &crate::HostLibraries, measured: &UnitHeaders, sanitizer: Option<Sanitizer>) -> Result<(), Diagnostics> {
    let dir = stage.0.join(format!("{}.unit", unit.object));
    let mut cc = unit_compiler(&dir, unit, recipe, libraries)?;
    if let Some(san) = sanitizer.filter(|_| unit.source.ends_with(".c")) {
        san.instrument(&mut cc);
    }
    cc.args(UNIT_CC).args([unit.source, "-o"]).arg(Path::new("..").join(unit.object));
    run(&mut cc, &dir, BUILD, "could not compile checked native host program")?;
    let report = fs::read(dir.join("unit.d")).map_err(|_| diagnostic(IO, "could not read compiler dependency inventory"))?;
    check_unit_headers(header_paths(&report)?, unit, measured)
}

/// Link `program.o`, the runtime's `objects` and the staged `archives` (paths relative
/// to `stage`) with the recipe's linker under `HOST_LINK`.
///
/// The compiler driver is not involved, so the linker is given no compiler runtime
/// archive: a symbol that only that archive defines stays undefined and the link fails.
/// The linker's dependency report must name every object and archive of the stage, and
/// every other file it opened must be an input of the recipe with unchanged bytes.
fn link_host(stage: &Stage, objects: &[&str], archives: &[PathBuf], recipe: &DarwinRecipe, sanitizer: Option<Sanitizer>) -> Result<(), Diagnostics> {
    let mut link = command("ld");
    substitute(&mut link, HOST_LINK, &recipe.resource, &recipe.tools.sdk.version);
    if let Some(runtime) = &recipe.runtime {
        // A release links the staged archives of its provider, or none.
        if archives != release_archives(runtime) || sanitizer.is_some() {
            return Err(diagnostic(BUILD, "unexpected link input in a services release"));
        }
        link.arg("-fatal_warnings");
    }
    // Use an absolute runtime directory as the only rpath. Measure the one additional
    // input before linking and require it in both ld's report and the load commands.
    let mut allowed = recipe.inputs.clone();
    let mut extra = None;
    link.arg("program.o").args(objects).args(archives);
    if let Some(san) = sanitizer {
        let path = recipe.resource.join("lib/darwin").join(san.library()).canonicalize()
            .map_err(|_| diagnostic(ENV, "the selected compiler has no requested sanitizer"))?;
        allowed.insert(path.clone(), file_digest(&path)?);
        link.arg("-rpath").arg(path.parent().expect("absolute runtime path")).arg(&path);
        extra = Some(path);
    }
    link.arg(sdk().join("usr/lib/libSystem.tbd"));
    let linked = run_output(&mut link, &stage.0, BUILD, "could not link checked native host program")?;
    // The linker reports its inputs by canonical path.
    let root = stage.0.canonicalize().map_err(|_| diagnostic(IO, "could not locate the build stage"))?;
    let archives: BTreeSet<_> = archives.iter().map(|archive| root.join(archive)).collect();
    check_host_link_warnings(&linked.stderr, &archives)?;
    let mut inputs = archives;
    inputs.insert(root.join("program.o"));
    inputs.extend(objects.iter().map(|object| root.join(object)));
    let report = fs::read(stage.0.join("link.d"))
        .map_err(|_| diagnostic(IO, "could not read linker dependency inventory"))?;
    let opened = link_inputs(&report, &inputs)?;
    if extra.as_ref().is_some_and(|path| !opened.contains(path)) {
        return Err(diagnostic(BUILD, "the linker did not report the requested sanitizer runtime"));
    }
    check_inputs(&allowed, opened)?;
    if let Some(runtime) = &recipe.runtime {
        let report = run(command("dyld_info").args(INSPECT), &stage.0, CLOSURE, "could not inspect linked import inventory")?;
        return check_linked_imports(&report, &release_imports(runtime));
    }
    let dylibs = run(command("dyld_info").args(HOST_INSPECT), &stage.0, CLOSURE, "could not inspect the linked libraries")?;
    match sanitizer {
        None => check_linked_dylibs(&dylibs),
        Some(san) => check_instrumented_dylibs(&dylibs, san, extra.as_deref().and_then(Path::parent).expect("sanitizer directory")),
    }
}

/// The archives a macOS release links, by path below its stage: those of its provider.
fn release_archives(runtime: &crate::HostLibraries) -> Vec<PathBuf> {
    if runtime.unix_provider().is_some() { runtime.linked_archives() } else { Vec::new() }
}

/// What a macOS release may import besides `IMPORTS`.
fn release_imports(runtime: &crate::HostLibraries) -> Vec<&'static str> {
    let mut imports = RUNTIME_IMPORTS.to_vec();
    if runtime.unix_provider().is_some() {
        imports.extend(unix_provider::imports());
    }
    imports
}

/// A development test binary must load precisely libSystem and the requested runtime.
fn check_instrumented_dylibs(bytes: &[u8], san: Sanitizer, dir: &Path) -> Result<(), Diagnostics> {
    let mut lines: Vec<_> = dylib_rows(bytes)?.collect();
    let library = format!("@rpath/{}", san.library());
    if lines.len() == 4 && lines[2] == "-rpaths:" && Path::new(lines[3]) == dir {
        lines[..2].sort_unstable();
        if lines[..2] == ["/usr/lib/libSystem.B.dylib", library.as_str()] {
            return Ok(());
        }
    }
    Err(diagnostic(CLOSURE, &format!("the instrumented test does not link exactly libSystem and its sanitizer: {lines:?}")))
}

/// A successful checked host link may report one thing: that a member of a staged
/// archive was built for a newer macOS than the deployment target. An installed archive
/// is built for the macOS it was installed on, and its bytes are the measured ones
/// either way. Every other report stops the build, as `-fatal_warnings` does in a
/// closed link.
fn check_host_link_warnings(stderr: &[u8], archives: &BTreeSet<PathBuf>) -> Result<(), Diagnostics> {
    let text = String::from_utf8_lossy(stderr);
    for line in text.lines().filter(|line| !line.trim().is_empty()) {
        // The member is `<archive>[<index>](<name>)`. The known archive path is taken
        // off first, since the path of a stage may hold any text of the report.
        let member_of_staged_archive = line.strip_prefix("ld: warning: object file (").is_some_and(|rest| {
            archives.iter().filter_map(|archive| archive.to_str()).any(|archive| {
                rest.strip_prefix(archive)
                    .filter(|member| member.starts_with('['))
                    .and_then(|member| member.split_once(") was built for newer 'macOS' version ("))
                    .is_some_and(|(_, versions)| versions.ends_with(&format!(") than being linked ({DEPLOYMENT})")))
            })
        });
        if !member_of_staged_archive {
            let mut errors = Diagnostics::new();
            errors.push(
                Diagnostic::error(BUILD, Span::DUMMY, "Apple ld reported an unexpected condition while linking the checked host program")
                    .with_note(line.to_owned()),
            );
            return Err(errors);
        }
    }
    Ok(())
}

/// The only dynamic library of a checked host program is `libSystem`.
fn check_linked_dylibs(bytes: &[u8]) -> Result<(), Diagnostics> {
    if !dylib_rows(bytes)?.eq(["/usr/lib/libSystem.B.dylib"]) {
        return Err(diagnostic(CLOSURE, "the checked host program links a dynamic library other than libSystem"));
    }
    Ok(())
}

/// Build only well-formed Core with checked OS calls, through the native host ABI.
/// This development path uses system services and the installed libraries measured in
/// `libraries`; it does not produce a release or a replayable closed-recipe record.
///
/// Every file the compiler and the linker read is bound. The generated unit is compiled
/// as in a closed build and may read the recipe's prelude headers only. The measured
/// library headers and static archives are copied into the private stage, each copy is
/// checked against its measured digest, and no installed prefix is passed to a tool.
/// Each unit of the host runtime is compiled in a directory of its own and reads the
/// copies of its libraries' headers and exactly the SDK and compiler headers of its
/// inventory in `libraries`, unchanged. The link is the recipe's linker under
/// `HOST_LINK`: its dependency report must name the stage's objects and archives and
/// inputs of the recipe, and nothing else.
///
/// A program with the `thread` effect runs under the host runtime even without a host
/// operation ([`crate::HostNeeds::of_program`]). Test suites and executables built here
/// get the default `[runtime]` values; [`build_checked_host_with_runtime`] takes the
/// manifest's.
pub fn build_checked_host(
    program: &makoto_core::Program,
    cases: &[makoto_core::FnId],
    recipe: &Recipe,
    libraries: &crate::HostLibraries,
    out_dir: &Path,
) -> Result<Artifact, Diagnostics> {
    let c = if cases.is_empty() { crate::emit_c(program, crate::Mode::Checked)? }
            else { crate::emit_test_suite(program, cases)? };
    build_host_unit(&c, program, recipe, libraries, out_dir, None)
}

/// [0.2] As [`build_checked_host`] for an executable, with the manifest's `[runtime]`
/// values (05 §11.1) compiled into the `main` of a program that runs under the host
/// runtime. They are part of the build: other values give another artifact.
pub fn build_checked_host_with_runtime(
    program: &makoto_core::Program,
    runtime: &crate::Runtime,
    recipe: &Recipe,
    libraries: &crate::HostLibraries,
    out_dir: &Path,
) -> Result<Artifact, Diagnostics> {
    let c = crate::emit_c_with_runtime(program, crate::Mode::Checked, runtime)?;
    build_host_unit(&c, program, recipe, libraries, out_dir, None)
}

/// Development-only host suite, including optional instrumentation of the generated
/// program and every C runtime unit. The caller cannot supply arbitrary C or linker flags.
pub fn build_checked_suite(
    program: &makoto_core::Program,
    cases: &[makoto_core::FnId],
    runtime: &crate::Runtime,
    recipe: &Recipe,
    libraries: &crate::HostLibraries,
    out_dir: &Path,
    sanitizer: Option<Sanitizer>,
) -> Result<Artifact, Diagnostics> {
    build_checked_suite_with_world(program, cases, runtime, recipe, libraries, out_dir, sanitizer, None)
}

/// Compare against explicit interpreter inputs. No world can enter a release recipe.
#[allow(clippy::too_many_arguments)]
pub fn build_checked_suite_with_world(
    program: &makoto_core::Program,
    cases: &[makoto_core::FnId],
    runtime: &crate::Runtime,
    recipe: &Recipe,
    libraries: &crate::HostLibraries,
    out_dir: &Path,
    sanitizer: Option<Sanitizer>,
    world: Option<crate::TestWorld<'_>>,
) -> Result<Artifact, Diagnostics> {
    let c = crate::emit_checked_suite(program, cases, runtime, world)?;
    build_host_unit(&c, program, recipe, libraries, out_dir, sanitizer)
}

/// Build `c`, emitted from `program`, with the units and libraries `program` needs. A
/// 0.2 program that needs the runtime starts through `mk_rt_main` (the emitter's rule),
/// so its own code may run on task stacks and is compiled with stack probes; a 0.1
/// program keeps its exact compile.
fn build_host_unit(
    c: &str,
    program: &makoto_core::Program,
    recipe: &Recipe,
    libraries: &crate::HostLibraries,
    out_dir: &Path,
    sanitizer: Option<Sanitizer>,
) -> Result<Artifact, Diagnostics> {
    if let PlatformRecipe::Windows(windows, tools) = &recipe.platform {
        if sanitizer.is_some() || windows.services {
            return Err(diagnostic(BUILD, "the Windows checked recipe requires an unextended recipe without sanitizers"));
        }
        let mut selected = windows.clone();
        let needs = crate::HostNeeds::of_program(program);
        if needs.runtime() {
            if libraries.needs() != needs {
                return Err(diagnostic(BUILD, "Windows services differ from the measured inputs"));
            }
            windows::services::attach(&mut selected, recipe.digest, libraries)?;
        }
        check_translation_unit(c)?;
        return windows::build(c, &selected, tools, out_dir);
    }
    if let PlatformRecipe::Linux(linux, tools) = &recipe.platform {
        if sanitizer.is_some() || linux.runtime.is_some() {
            return Err(diagnostic(BUILD, "the static Linux recipe cannot run a sanitizer build or reuse a release runtime"));
        }
        let needs = crate::HostNeeds::of_program(program);
        let mut measured = linux.clone();
        if needs.runtime() {
            if needs != libraries.needs() {
                return Err(diagnostic(BUILD, "the Linux runtime requirements differ from the measured inputs"));
            }
            linux::attach_runtime(&mut measured, recipe.digest, libraries.clone(), false)?;
        }
        check_translation_unit(c)?;
        return linux::build(c, &measured, tools, out_dir);
    }
    let recipe = recipe.darwin()?;
    if recipe.runtime.is_some() {
        return Err(diagnostic(BUILD, "a services release recipe cannot build a development suite"));
    }
    let needs = crate::HostNeeds::of_program(program);
    let probes = needs.runtime() && crate::profile::uses_02(program);
    compile_host(c, needs, probes, recipe, libraries, out_dir, sanitizer)
}

fn compile_host(
    c: &str,
    needs: crate::HostNeeds,
    probes: bool,
    recipe: &DarwinRecipe,
    libraries: &crate::HostLibraries,
    out_dir: &Path,
    sanitizer: Option<Sanitizer>,
) -> Result<Artifact, Diagnostics> {
    check_translation_unit(c)?;
    check_tools(recipe)?;
    let units = compiled_units(needs);
    let inventories = units
        .iter()
        .map(|unit| libraries.unit_headers(unit))
        .collect::<Option<Vec<_>>>()
        .ok_or_else(|| diagnostic(BUILD, "the checked host build needs a header inventory of the host runtime that was not measured for this command"))?;
    let stage = Stage::new(out_dir)?;
    let staged = libraries.stage_archives(needs, &stage.0)?;
    let library = |name: &str| staged.get(name).cloned()
        .ok_or_else(|| diagnostic(BUILD, "a host library of the checked host build was not staged"));
    compile_generated(&stage, c, recipe, probes, sanitizer)?;
    for (unit, measured) in units.iter().zip(inventories) {
        compile_unit(&stage, unit, recipe, libraries, measured, sanitizer)?;
    }

    let mut archives = Vec::new();
    if needs.tls() { archives.push(library("openssl")?.join("lib/libssl.a")); }
    if needs.crypto() || needs.tls() { archives.push(library("openssl")?.join("lib/libcrypto.a")); }
    if needs.bls() { archives.push(library("blst")?.join("lib/libblst.a")); }
    let objects: Vec<_> = units.iter().map(|unit| unit.object).collect();
    link_host(&stage, &objects, &archives, recipe, sanitizer)?;
    publish(&stage, out_dir, &c)
}

#[cfg(test)]
mod staging_tests;

#[cfg(test)]
mod tests {
    use super::*;

    fn unit(source: &'static str) -> Unit {
        Unit { name: source, source, object: "unit.o", text: "", defines: &[], includes: &[], headers: &[] }
    }

    #[test]
    fn a_host_runtime_compile_reads_its_inventory_and_staged_library_headers_only() {
        let temp = Stage::new(&std::env::temp_dir()).unwrap();
        let header = |name: &str, bytes: &[u8]| {
            let path = temp.0.join(name);
            fs::write(&path, bytes).unwrap();
            path
        };
        let (socket, netdb) = (header("socket.h", b"socket"), header("netdb.h", b"netdb"));
        let mut measured = UnitHeaders::default();
        measured.files.insert(socket.clone(), file_digest(&socket).unwrap());
        measured.staged = ["host-libs/openssl/include/openssl/evp.h", "host-libs/blst/include/blst.h"].map(str::to_owned).into();
        let host = unit("host.c");
        let check = |paths: &[&Path]| check_unit_headers(paths.iter().map(|p| p.to_path_buf()).collect(), &host, &measured);
        let refusal = |paths: &[&Path]| check(paths).unwrap_err().iter().map(|d| format!("{} {}", d.code, d.message)).collect::<String>();
        let source = Path::new("host.c");
        check(&[
            source,
            &socket,
            Path::new("host-libs/openssl/include/openssl/evp.h"),
            Path::new("host-libs/blst/include/blst.h"),
        ])
        .unwrap();
        // A header of the SDK that the inventory does not hold: the old check accepted
        // every file below the SDK and the compiler.
        assert!(refusal(&[source, &netdb]).contains("outside the measured host libraries and the header inventory"));
        for outside in [
            // An installed prefix, the working directory and other staged files.
            "/opt/homebrew/opt/openssl@3/include/openssl/evp.h",
            "/usr/local/include/blst.h",
            "other.h",
            "host_io.h",
            "program.c",
            // A path that begins in the stage's library copies and leaves them.
            "host-libs/../x.h",
            "host-libs/openssl/../../../x.h",
            "./host.c",
        ] {
            let refused = refusal(&[source, Path::new(outside)]);
            assert!(refused.starts_with(BUILD) && refused.contains(outside) && refused.contains("outside the measured"), "{outside}: {refused}");
        }
        // A spelling of an inventoried header through `..` is another path, and is refused.
        let detour = temp.0.join("sub/../socket.h");
        assert!(refusal(&[source, &detour]).contains("outside the measured"));
        // The inventoried path with other bytes.
        fs::write(&socket, b"another socket.h").unwrap();
        let changed = refusal(&[source, &socket]);
        assert!(changed.starts_with(BUILD) && changed.contains("socket.h") && changed.contains("changed after it was measured"), "{changed}");
        fs::write(&socket, b"socket").unwrap();
        // A report that does not name the unit's own source is not a report of the unit.
        assert!(refusal(&[&socket]).contains("missing checked host source"));
        assert!(refusal(&[Path::new("host_crypto.c"), &socket]).contains("outside the measured"));
        // An inventoried header the compile did not read: a header that tests for it
        // with `__has_include` took its other branch.
        let (evp, blst) = (Path::new("host-libs/openssl/include/openssl/evp.h"), Path::new("host-libs/blst/include/blst.h"));
        let unread = refusal(&[source, evp, blst]);
        assert!(unread.starts_with(BUILD) && unread.contains("did not read") && unread.contains("socket.h"), "{unread}");
        // The same holds for a library header: the unit was inventoried reading it.
        let unread = refusal(&[source, &socket, evp]);
        assert!(unread.starts_with(BUILD) && unread.contains("did not read host-libs/blst/include/blst.h"), "{unread}");
        // A library header the unit was not inventoried with, though the stage holds it,
        // and another spelling of one it was: a volume that ignores case resolves both.
        for other in ["host-libs/openssl/include/openssl/ssl.h", "host-libs/openssl/include/openssl/EVP.h", "host-libs/blst/include/sub dir/blst.h", "host-libs"] {
            let refused = refusal(&[source, &socket, evp, blst, Path::new(other)]);
            assert!(refused.starts_with(BUILD) && refused.contains(other) && refused.contains("outside the measured"), "{other}: {refused}");
        }
        assert_eq!(staged_header(Path::new("host-libs/openssl/include/./openssl//evp.h")).as_deref(), Some("host-libs/openssl/include/openssl/evp.h"));
    }

    #[test]
    fn the_host_link_is_the_closed_link_with_staged_inputs_and_one_known_report() {
        // The closed recipe's link without `-fatal_warnings`, with `-dead_strip`, and with
        // its inputs supplied by the build: the same linker settings and search rules.
        let closed: Vec<_> = LINK.iter().copied().filter(|arg| !matches!(*arg, "-fatal_warnings" | "program.o" | "{sdk}/usr/lib/libSystem.tbd")).collect();
        let host: Vec<_> = HOST_LINK.iter().copied().filter(|arg| !matches!(*arg, "-dead_strip" | "-S")).collect();
        assert_eq!(host, closed);
        assert!(HOST_LINK.contains(&"-dead_strip") && HOST_LINK.contains(&"-S"));
        assert!(HOST_LINK.contains(&"-Z") && HOST_LINK.contains(&"-ignore_auto_link") && HOST_LINK.contains(&"-dependency_info"));

        let archive = PathBuf::from("/stage/host-libs/openssl/lib/libssl.a");
        let archives = BTreeSet::from([archive.clone()]);
        let newer = |path: &str, linked: &str| format!("ld: warning: object file ({path}[3](libssl-lib-d1_lib.o)) was built for newer 'macOS' version (27.0) than being linked ({linked})\n");
        let known = newer("/stage/host-libs/openssl/lib/libssl.a", DEPLOYMENT);
        check_host_link_warnings(b"", &archives).unwrap();
        check_host_link_warnings(format!("{known}\n{known}").as_bytes(), &archives).unwrap();
        for unexpected in [
            // The same report about an archive that is not a staged copy.
            newer("/opt/homebrew/Cellar/openssl@3/3.5.10/lib/libssl.a", DEPLOYMENT),
            // Another deployment target than the recipe's.
            newer("/stage/host-libs/openssl/lib/libssl.a", "13.0"),
            "ld: warning: ignoring duplicate libraries: 'libcrypto.a'\n".to_owned(),
            "ld: warning: object file (/stage/host-libs/openssl/lib/libssl.a[3](x.o)) has no symbols\n".to_owned(),
            format!("{known}ld: warning: search path '/usr/local/lib' not found\n"),
            // A path that only begins like the staged archive's.
            newer("/stage/host-libs/openssl/lib/libssl.a.other", DEPLOYMENT),
        ] {
            let refused = check_host_link_warnings(unexpected.as_bytes(), &archives).unwrap_err();
            let refused = refused.iter().next().unwrap();
            assert_eq!(refused.code, BUILD, "{unexpected}");
            assert!(refused.notes.iter().any(|note| unexpected.contains(note.as_str())), "{unexpected}: {refused:?}");
        }

        // A stage whose own path holds a bracket: the archive is matched whole.
        let bracket = BTreeSet::from([PathBuf::from("/out/build[arm]/stage/host-libs/blst/lib/libblst.a")]);
        check_host_link_warnings(newer("/out/build[arm]/stage/host-libs/blst/lib/libblst.a", DEPLOYMENT).as_bytes(), &bracket).unwrap();
        assert!(check_host_link_warnings(newer("/out/build", DEPLOYMENT).as_bytes(), &bracket).is_err());
        // Nor does the text of the report itself in the path of a stage end the path.
        let quoting = "/out/x) was built for newer 'macOS' version (1/host-libs/blst/lib/libblst.a";
        check_host_link_warnings(newer(quoting, DEPLOYMENT).as_bytes(), &BTreeSet::from([PathBuf::from(quoting)])).unwrap();

        let dylibs = "program [arm64]:\n    -linked_dylibs:\n        attributes       load path\n                         /usr/lib/libSystem.B.dylib\n";
        check_linked_dylibs(dylibs.as_bytes()).unwrap();
        for san in [Sanitizer::Address, Sanitizer::Thread] {
            let instrumented = format!("{dylibs}                 @rpath/{}\n-rpaths:\n     /clang/lib/darwin\n", san.library());
            let dir = Path::new("/clang/lib/darwin");
            assert!(check_instrumented_dylibs(instrumented.as_bytes(), san, Path::new("/wrong")).is_err());
            check_instrumented_dylibs(instrumented.as_bytes(), san, dir).unwrap();
            assert!(check_linked_dylibs(instrumented.as_bytes()).is_err());
            assert!(check_instrumented_dylibs(dylibs.as_bytes(), san, dir).is_err());
            assert!(check_instrumented_dylibs(format!("{instrumented}extra\n").as_bytes(), san, dir).is_err());
        }
        for other in [
            format!("{dylibs}                         /usr/lib/libz.1.dylib\n"),
            dylibs.replace("/usr/lib/libSystem.B.dylib", "/opt/homebrew/opt/openssl@3/lib/libcrypto.3.dylib"),
            String::new(),
        ] {
            assert_eq!(check_linked_dylibs(other.as_bytes()).unwrap_err().iter().next().unwrap().code, CLOSURE);
        }
    }

    #[test]
    fn a_link_report_names_every_staged_input_and_nothing_else_outside_the_recipe() {
        let record = |op: u8, name: &str| [&[op][..], name.as_bytes(), &[0]].concat();
        let stub = sdk().join("usr/lib/libSystem.tbd");
        let stub = stub.to_str().unwrap();
        let (object, host, archive) = ("/stage/program.o", "/stage/host.o", "/stage/host-libs/openssl/lib/libcrypto.a");
        let staged: BTreeSet<_> = [object, host, archive].into_iter().map(PathBuf::from).collect();
        let report = |inputs: &[&str]| {
            let mut bytes = record(0x00, "@(#)PROGRAM:ld PROJECT:ld-1\n");
            for input in inputs {
                bytes.extend(record(0x10, input));
            }
            bytes.extend(record(0x11, "/absent/libSystem.dylib"));
            bytes.extend(record(0x40, "/stage/program"));
            bytes
        };
        // What the stage supplied is accounted for; the rest is checked against the recipe.
        let rest = link_inputs(&report(&[object, host, archive, stub]), &staged).unwrap();
        assert_eq!(rest, BTreeSet::from([PathBuf::from(stub)]));
        // The compiler runtime archive, or any other file, is an input outside the stage:
        // it is returned, and `check_inputs` refuses it because the recipe does not hold it.
        let runtime = "/toolchain/lib/clang/21/lib/darwin/libclang_rt.osx.a";
        let rest = link_inputs(&report(&[object, host, archive, stub, runtime]), &staged).unwrap();
        assert!(rest.contains(Path::new(runtime)));
        let recipe = BTreeMap::from([(PathBuf::from(stub), digest(DigestKind::Tool, b"stub"))]);
        let refused = check_inputs(&recipe, BTreeSet::from([PathBuf::from(runtime)])).unwrap_err();
        assert!(refused.iter().any(|d| d.code == BUILD && d.message.contains("outside the selected recipe")), "{refused:?}");
        // A staged input the linker did not open, and a report without the umbrella stub.
        assert!(link_inputs(&report(&[object, archive, stub]), &staged).is_err());
        assert!(link_inputs(&report(&[object, host, archive]), &staged).is_err());
        // One object, as in a closed link.
        let closed = BTreeSet::from([PathBuf::from(object)]);
        assert_eq!(link_inputs(&report(&[object, stub]), &closed).unwrap().len(), 1);
        assert!(link_inputs(&report(&[stub]), &closed).is_err());
    }

    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    fn refusal(result: Result<(), Diagnostics>) -> String {
        result.unwrap_err().iter().map(|d| format!("{} {} {}\n", d.code, d.message, d.notes.join("\n"))).collect()
    }

    /// The real host runtime under the recipe's tools. Its units read SDK headers that
    /// the generated prelude does not, so the recipe's inputs do not cover them. Each
    /// unit's compile is accepted against exactly its inventory, and that of the network
    /// unit is refused when the inventory holds other bytes for one header, does not hold
    /// it, or holds one more.
    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    #[test]
    fn the_host_runtime_compiles_against_its_inventoried_headers_and_no_others() {
        let recipe = Recipe::for_target(Target::Arm64AppleMacos).unwrap();
        let darwin = recipe.darwin().unwrap();
        let files = crate::HostNeeds::of(makoto_core::HostOp::Open);
        let libraries = crate::HostLibraries::measure(files, &crate::HostPrefixes { openssl: Vec::new(), blst: Vec::new() }).unwrap();
        assert!(recipe.clone().with_services_runtime(libraries.clone()).is_err());
        let with_headers = |data| libraries.with_stand_in_inventory(files, data).unwrap();
        let services = recipe.clone().with_services_runtime(with_headers(b"a")).unwrap();
        assert_eq!(services.id(), SERVICES_RECIPE_ID);
        assert_eq!(recipe.id(), "cc-macos-arm64/1");
        assert_ne!(services.digest(), recipe.digest());
        assert_eq!(services.digest(), recipe.clone().with_services_runtime(with_headers(b"a")).unwrap().digest());
        assert_ne!(services.digest(), recipe.clone().with_services_runtime(with_headers(b"b")).unwrap().digest());
        assert!(services.with_services_runtime(with_headers(b"a")).is_err());
        let units = compiled_units(files);
        assert_eq!(units.iter().map(|unit| unit.name).collect::<Vec<_>>(), ["host.c", "host_net.c", "rt_sched.c", "rt_switch_arm64.S"]);
        let inventories = inventory_units(&units, &libraries, &recipe).unwrap();
        // Each unit reads the headers of its own operations: files and directories in the
        // host unit, sockets in the network unit, which the checks below compile.
        for name in ["sdk/usr/include/dirent.h", "sdk/usr/include/stdio.h", "sdk/usr/include/sys/stat.h"] {
            assert!(inventories[0].logical.contains_key(name), "{name}");
        }
        let (net, inventory) = (units[1], inventories[1].clone());
        assert_eq!(inventory.files.len(), inventory.logical.len());
        for name in ["sdk/usr/include/sys/socket.h", "sdk/usr/include/netdb.h", "sdk/usr/include/stdio.h"] {
            assert!(inventory.logical.contains_key(name), "{name}");
        }
        let socket = sdk().join("usr/include/sys/socket.h");
        assert_eq!(inventory.files.get(&socket), Some(&file_digest(&socket).unwrap()));
        // The recipe's SDK identity is the prelude's headers: it does not hold this one.
        assert!(!darwin.inputs.contains_key(&socket));
        assert!(inventory.logical.keys().all(|name| name.starts_with("sdk/") || name.starts_with("resource/")));
        // The same compiler and the same files: the inventory is reproducible.
        assert_eq!(inventory_units(&units, &libraries, &recipe).unwrap(), inventories);
        // The runtime's own headers are its text, not inventoried inputs; the context
        // switch reads nothing but the SDK's settings.
        let own = |name: &str| name.ends_with("/rt_abi.h") || name.ends_with("/rt_internal.h");
        assert!(inventories.iter().all(|unit| unit.staged.is_empty() && !unit.logical.keys().any(|name| own(name))));
        assert_eq!(inventories[3].logical.keys().collect::<Vec<_>>(), ["sdk/SDKSettings.json"]);

        let compile = |unit: &Unit, measured: &UnitHeaders| {
            let stage = Stage::new(&std::env::temp_dir()).unwrap();
            compile_unit(&stage, unit, darwin, &libraries, measured, None)?;
            assert!(stage.0.join(unit.object).is_file());
            Ok(())
        };
        for (unit, measured) in units.iter().zip(&inventories) {
            compile(*unit, measured).unwrap();
        }
        // The header on disk is not the one the inventory measured.
        let mut other = inventory.clone();
        other.files.insert(socket.clone(), digest(DigestKind::Tool, b"another socket.h"));
        let changed = refusal(compile(net, &other));
        assert!(changed.starts_with(BUILD) && changed.contains("sys/socket.h") && changed.contains("changed after it was measured"), "{changed}");
        // The same holds for a header that the recipe measured for the prelude: a unit's
        // headers are compared with the unit's inventory, and none is accepted by name.
        let shared = inventory.files.keys().find(|path| darwin.inputs.contains_key(*path) && path.extension().is_some_and(|e| e == "h")).unwrap().clone();
        let mut stale = inventory.clone();
        stale.files.insert(shared.clone(), digest(DigestKind::Tool, b"another prelude header"));
        let changed = refusal(compile(net, &stale));
        assert!(changed.starts_with(BUILD) && changed.contains(shared.to_str().unwrap()) && changed.contains("changed after it was measured"), "{changed}");
        // The compile reads a header the inventory does not hold.
        let mut without = inventory.clone();
        without.files.remove(&socket);
        let outside = refusal(compile(net, &without));
        assert!(outside.starts_with(BUILD) && outside.contains("sys/socket.h") && outside.contains("outside the measured host libraries and the header inventory"), "{outside}");
        // The inventory holds a header the compile does not read, as when a header that
        // was probed with `__has_include` at measurement time is gone at build time.
        let fnmatch = sdk().join("usr/include/fnmatch.h");
        assert!(!inventory.files.contains_key(&fnmatch));
        let mut wider = inventory.clone();
        wider.files.insert(fnmatch.clone(), file_digest(&fnmatch).unwrap());
        let unread = refusal(compile(net, &wider));
        assert!(unread.starts_with(BUILD) && unread.contains("fnmatch.h") && unread.contains("did not read"), "{unread}");
        // The prelude's inventory, which is all the recipe binds, does not admit the unit.
        let prelude = UnitHeaders { files: darwin.inputs.clone(), ..UnitHeaders::default() };
        assert!(refusal(compile(net, &prelude)).contains("outside the measured host libraries and the header inventory"));

        // A probe is a dependency: the report of a unit names a header it only tested
        // for, so the inventory holds it and its removal is noticed.
        let probing = Unit { name: "probe.c", source: "probe.c", object: "probe.o", text: "#if __has_include(<fnmatch.h>)\nint found;\n#endif\n", defines: &[], includes: &[], headers: &[] };
        let probed = inventory_units(&[&probing], &libraries, &recipe).unwrap().remove(0);
        // The compiler reads the settings of the SDK for every unit and reports them.
        let settings = sdk().join("SDKSettings.json");
        assert_eq!(probed.files.keys().collect::<Vec<_>>(), [&settings, &fnmatch]);
        compile(&probing, &probed).unwrap();
        let mut unprobed = probed.clone();
        unprobed.files.remove(&fnmatch);
        let absent = refusal(compile(&probing, &unprobed));
        assert!(absent.contains("fnmatch.h") && absent.contains("outside the measured"), "{absent}");
        // Inline assembly is refused in a unit of the host runtime: `.incbin` reads a
        // file that no dependency report names. Assembler labels, which the SDK's
        // headers use to rename symbols, are not inline assembly.
        let assembling = Unit {
            name: "asm.c",
            source: "asm.c",
            object: "asm.o",
            text: "extern int renamed(void) __asm(\"_other\");\n__asm__(\".incbin \\\"/etc/hosts\\\"\");\n",
            defines: &[],
            includes: &[],
            headers: &[],
        };
        let refused = refusal(compile(&assembling, &UnitHeaders::default()));
        assert!(refused.starts_with(BUILD) && refused.contains("inline assembly is disabled"), "{refused}");
        let labelled = Unit { text: "extern int renamed(void) __asm(\"_other\");\n", ..assembling };
        let bare = inventory_units(&[&labelled], &libraries, &recipe).unwrap().remove(0);
        assert_eq!(bare.files.keys().collect::<Vec<_>>(), [&settings]);
        compile(&labelled, &bare).unwrap();
    }

    /// The checked host link is the recipe's linker, so no compiler runtime archive is
    /// among its inputs. The clang driver adds `libclang_rt.osx.a`, which no digest
    /// covers, and takes from it what a program asks for.
    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    #[test]
    fn the_host_link_has_no_compiler_runtime_archive_to_read() {
        let recipe = Recipe::for_target(Target::Arm64AppleMacos).unwrap();
        let darwin = recipe.darwin().unwrap();
        // The imports of the linked program, which exits with zero.
        let link = |source: &str| {
            let stage = Stage::new(&std::env::temp_dir()).unwrap();
            compile_program(&stage, source, darwin, false)?;
            link_host(&stage, &[], &[], darwin, None)?;
            let status = Command::new(stage.0.join("program")).status().unwrap();
            assert_eq!(status.code(), Some(0));
            run(command("dyld_info").args(INSPECT), &stage.0, CLOSURE, "could not inspect linked import inventory").map(|imports| String::from_utf8(imports).unwrap())
        };
        // Everything this link opened is the stage's object or an input of the recipe.
        assert!(!link("int main(void) { return 0; }\n").unwrap().contains("___udivti3"));
        // A helper that libSystem exports is resolved there, as in a closed link.
        let division = "unsigned __int128 quotient(unsigned __int128 a, unsigned __int128 b) { return a / b; }\nint main(int argc, char **argv) { (void)argv; unsigned __int128 n = (unsigned __int128)argc << 70; return (int)quotient(n, n + (unsigned)argc); }\n";
        let imports = link(division).unwrap();
        assert!(imports.contains("___udivti3") && imports.contains("/usr/lib/libSystem.B.dylib"), "{imports}");
        // `__builtin_available` calls a function that only the compiler runtime archive
        // defines. A driver link takes it from that archive; this link has no such input.
        let refused = link("int main(void) { if (__builtin_available(macOS 99.0, *)) { return 1; } return 0; }\n").unwrap_err();
        let refused = refusal(Err(refused));
        assert!(refused.starts_with(BUILD) && refused.contains("could not link checked native host program") && refused.contains("___isPlatformVersionAtLeast"), "{refused}");
    }

    /// A file named `.a` need not be a static archive. A dynamic library under that
    /// name is measured by content like any other file, and a link against it records
    /// its install name, so the program would load whatever is at that path when it
    /// runs. The checked host link inspects what it linked and refuses a program whose
    /// dynamic libraries are not `libSystem` alone, so no such program is published.
    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    #[test]
    fn a_dynamic_library_named_as_an_archive_is_not_linked_into_a_program() {
        let recipe = Recipe::for_target(Target::Arm64AppleMacos).unwrap();
        let darwin = recipe.darwin().unwrap();
        let stage = Stage::new(&std::env::temp_dir()).unwrap();
        compile_program(&stage, "extern int next(int);\nint main(int argc, char **argv) { (void)argv; return next(argc) - 2; }\n", darwin, false).unwrap();
        let archive = Path::new("host-libs/blst/lib/libblst.a");
        fs::create_dir_all(stage.0.join(archive).parent().unwrap()).unwrap();
        fs::write(stage.0.join("next.c"), "int next(int n) { return n + 1; }\n").unwrap();
        let mut cc = command("clang");
        cc.args(["--no-default-config", "-target", &format!("arm64-apple-macos{DEPLOYMENT}"), "-isysroot"]).arg(sdk());
        cc.args(["-dynamiclib", "-install_name", "/nonexistent/libnext.dylib", "next.c", "-o"]).arg(archive);
        run(&mut cc, &stage.0, BUILD, "could not build a dynamic library").unwrap();
        assert!(!fs::read(stage.0.join(archive)).unwrap().starts_with(b"!<arch>\n"));
        let refused = refusal(link_host(&stage, &[], &[archive.to_path_buf()], darwin, None));
        assert!(refused.starts_with(CLOSURE) && refused.contains("links a dynamic library other than libSystem"), "{refused}");
    }

    /// The output of a checked host link does not name its stage. An object with debug
    /// information would put its own path in the debug map; `-S` leaves the map out.
    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    #[test]
    fn a_host_link_of_objects_with_debug_information_is_reproducible() {
        let recipe = Recipe::for_target(Target::Arm64AppleMacos).unwrap();
        let darwin = recipe.darwin().unwrap();
        let linked = || {
            let stage = Stage::new(&std::env::temp_dir()).unwrap();
            compile_program(&stage, "extern int next(int);\nint main(int argc, char **argv) { (void)argv; return next(argc) - 2; }\n", darwin, false).unwrap();
            fs::write(stage.0.join("debug.c"), "int next(int n) { return n + 1; }\n").unwrap();
            let mut cc = command("clang");
            substitute(&mut cc, CC_ARGS, &darwin.resource, &recipe.tools().sdk.version);
            cc.args(["-g", "-c", "debug.c", "-o", "debug.o"]);
            run(&mut cc, &stage.0, BUILD, "could not compile an object with debug information").unwrap();
            link_host(&stage, &["debug.o"], &[], darwin, None).unwrap();
            let bytes = fs::read(stage.0.join("program")).unwrap();
            let name = stage.0.file_name().unwrap().as_encoded_bytes().to_vec();
            (bytes, name)
        };
        let ((first, first_stage), (second, second_stage)) = (linked(), linked());
        assert_ne!(first_stage, second_stage);
        assert!(!first.windows(first_stage.len()).any(|window| window == first_stage));
        assert_eq!(first, second);
    }

    #[test]
    fn compiler_inputs_are_closed() {
        for bad in [
            "#include <time.h>",
            "#include \"other.h\"",
            "#define FLAG 1",
            "int foo(void) { return __LINE__; }",
            "void f(void) { asm(\"\"); }",
            "_Pragma(\"once\")",
            "#include_next <stdio.h>",
            "#embed \"data\"",
            "#pragma clang module import other",
            "#include <stdio.h> /* extra */",
        ] {
            assert!(check_translation_unit(bad).is_err(), "accepted {bad:?}");
        }
        check_translation_unit("#include <stdint.h>\nint main(void){ return 0; }").unwrap();
        let hinted = "static inline __attribute__((always_inline)) int mk_fn5(void);";
        check_translation_unit(hinted).unwrap();
        assert!(check_translation_unit(&hinted.replace("always_inline", "constructor")).is_err());
        assert!(check_translation_unit(&hinted.replace("int mk_fn5", "__attribute__((constructor)) int mk_fn5")).is_err());
        // D-212: the exact register-clearing prefix, and its guard only in its prelude slot.
        let clearing = format!("{}int mk_fn5(void);", crate::emit::CLEAR_REGISTERS);
        check_translation_unit(&clearing).unwrap();
        assert!(check_translation_unit(&clearing.replace("noinline, ", "")).is_err());
        assert!(check_translation_unit(&clearing.replace("\"all\"", "\"used\"")).is_err());
        let guarded = format!("{}\n{}{}\n{clearing}", crate::emit::HEADER, crate::tasks::ATOMIC_PRELUDE, crate::emit::CLEAR_REGISTERS_GUARD);
        check_translation_unit(&guarded).unwrap();
        let alone = format!("{}\n{}\n{clearing}", crate::emit::HEADER, crate::emit::CLEAR_REGISTERS_GUARD);
        check_translation_unit(&alone).unwrap();
        assert!(check_translation_unit(&alone.replace("__aarch64__", "__arm__")).is_err());
        assert!(check_translation_unit(&format!("{clearing}\n{}", crate::emit::CLEAR_REGISTERS_GUARD)).is_err());
        let prelude = [
            crate::emit::HEADER,
            include_str!("utf8.c"),
            include_str!("crc64.c"),
            include_str!("parallel.c"),
        ]
        .join("\n");
        check_translation_unit(&prelude).unwrap();
        for dispatch in ["", include_str!("parallel.c")] {
            let target = crate::parallel_loops::INTERLEAVE_TARGET;
            let unit = format!("{}\n\n{target}{dispatch}", crate::emit::HEADER);
            check_translation_unit(&unit).unwrap();
            assert!(check_translation_unit(&unit.replace("__arm64__", "__OTHER__")).is_err());
        }
        assert!(check_translation_unit(&prelude.replacen("mk_utf8_scalar", "other", 1)).is_err());
        let owned_stdin = format!("{}\n{}", crate::emit::HEADER, crate::emit::OWNED_STDIN);
        check_translation_unit(&owned_stdin).unwrap();
        assert!(check_translation_unit(&owned_stdin.replace("flockfile(stdin)", "flockfile(stdout)")).is_err());
        let sha256 = include_str!("sha256.c");
        for before in ["", include_str!("crc16.c")] {
            let unit = format!("{}\n{before}{sha256}\n", crate::emit::HEADER);
            check_translation_unit(&unit).unwrap();
            let changed = unit.replacen("MK_SHA256_TEST_PORTABLE", "MK_CHANGED", 1);
            assert!(check_translation_unit(&changed).is_err());
        }
        for before in ["", sha256] {
            let unit = format!("{}\n{before}{}\n", crate::emit::HEADER, include_str!("unroll.h"));
            check_translation_unit(&unit).unwrap();
            assert!(check_translation_unit(&unit.replace("unroll(full)", "unroll(disable)")).is_err());
        }
        let product = format!("{}\n{}\n", crate::emit::HEADER, crate::integer::PRODUCT_PRELUDE);
        check_translation_unit(&product).unwrap();
        assert!(check_translation_unit(&product.replace("limit / left", "left / limit")).is_err());
        for preceding in ["", crate::integer::PRODUCT_PRELUDE] {
            let unit = format!("{}\n{preceding}{}\n", crate::emit::HEADER, crate::integer::SUM_PRELUDE);
            check_translation_unit(&unit).unwrap();
            assert!(check_translation_unit(&unit.replace("__builtin_sub_overflow", "__builtin_trap")).is_err());
        }
        for prefix in ["", sha256, include_str!("unroll.h")] {
            let unit = format!("{}\n{prefix}{}\n", crate::emit::HEADER, crate::emit::LOCAL_DECLARATIONS);
            check_translation_unit(&unit).unwrap();
            assert!(check_translation_unit(&unit.replace("((unused))", "((constructor))")).is_err());
        }
        for utf8 in ["", include_str!("utf8.c")] {
            let fused = [include_str!("crc64.c"), include_str!("copy_crc.c")].concat();
            for crc in ["", include_str!("crc64.c"), fused.as_str()] {
                for ccitt in ["", include_str!("crc16.c")] {
                    let checksums = format!("{crc}{ccitt}");
                    let unit = [crate::emit::HEADER, utf8, &checksums, include_str!("parallel.c")]
                        .join("\n");
                    check_translation_unit(&unit).unwrap();
                    if !ccitt.is_empty() {
                        let changed = unit.replacen("#define MK_CCITT_B1", "#define OTHER_B1", 1);
                        assert!(check_translation_unit(&changed).is_err());
                    }
                }
            }
        }
        assert!(check_translation_unit(&prelude.replacen(
            "#define MK_CRC64_1",
            "#define OTHER_1",
            1
        ))
        .is_err());
        assert!(check_translation_unit(&format!("{prelude}\n#define EXTRA 1")).is_err());
        assert_ne!(generated_c_digest("x"), digest(DigestKind::Artifact, b"x"));
    }

    #[test]
    fn input_audit_rejects_unbound_and_changed_files() {
        let temp = Stage::new(&std::env::temp_dir()).unwrap();
        let header = temp.0.join("header.h");
        fs::write(&header, b"original").unwrap();
        let known = BTreeMap::from([(header.clone(), file_digest(&header).unwrap())]);
        check_inputs(&known, BTreeSet::from([header.clone()])).unwrap();
        fs::write(&header, b"changed").unwrap();
        for input in [header, temp.0.join("unknown.h")] {
            let err = check_inputs(&known, BTreeSet::from([input])).unwrap_err();
            assert_eq!(err.iter().next().unwrap().code, BUILD);
        }
        assert!(header_paths(b"unexpected: program.c").is_err());
        assert!(header_paths(b"program.o: program.c\nextra.o: different.c").is_err());
        let object = BTreeSet::from([PathBuf::from("program.o")]);
        for malformed in [&b""[..], b"\x10missing-terminator", b"\x55unknown-record\0"] {
            assert!(link_inputs(malformed, &object).is_err());
        }
    }

    #[test]
    fn earlier_dyld_info_spacing_preserves_the_loader_checks() {
        let report = "program [arm64]:\n    -linked_dylibs:\n        attributes     load path\n                       /usr/lib/libSystem.B.dylib\n";
        check_linked_dylibs(report.as_bytes()).unwrap();
        let imports = "    -imports:\n        0x0000 _exit (from libSystem)\n";
        check_imports(format!("{report}{imports}").as_bytes()).unwrap();

        let san = Sanitizer::Address;
        let dir = Path::new("/clang/lib/darwin");
        let instrumented = format!("{report}                       @rpath/{}\n", san.library());
        assert!(check_instrumented_dylibs(instrumented.as_bytes(), san, dir).is_err());
        let with_path = format!("{instrumented}    -rpaths:\n        /clang/lib/darwin\n");
        check_instrumented_dylibs(with_path.as_bytes(), san, dir).unwrap();

        for bad in [
            report.replace("arm64", "x86_64"),
            report.replace("load path", "path"),
            report.replace("/usr/lib/", "weak /usr/lib/"),
            format!("{report}                       /usr/lib/libz.1.dylib\n"),
        ] {
            assert!(check_linked_dylibs(bad.as_bytes()).is_err());
            assert!(check_imports(format!("{bad}{imports}").as_bytes()).is_err());
        }
    }

    #[test]
    fn reject_incomplete_or_unrecognized_loader_inventory() {
        let prefix = "program [arm64]:\n    -linked_dylibs:\n        attributes       load path\n                         /usr/lib/libSystem.B.dylib\n    -imports:\n";
        assert!(check_imports(b"").is_err());
        assert!(check_imports(b"program [arm64]:\n    missing LC_UUID load command").is_err());
        assert!(check_imports(
            prefix
                .replace("/usr/lib/libSystem.B.dylib", "bad")
                .as_bytes()
        )
        .is_err());
        check_imports(prefix.as_bytes()).unwrap();
        for symbol in IMPORTS {
            check_imports(format!("{prefix}0x0000 {symbol} (from libSystem)\n").as_bytes())
                .unwrap();
        }
        for symbol in RUNTIME_IMPORTS {
            let report = format!("{prefix}0x0000 {symbol} (from libSystem)\n");
            assert!(check_imports(report.as_bytes()).is_err());
            check_linked_imports(report.as_bytes(), RUNTIME_IMPORTS).unwrap();
        }
        for import in ["_unknown (from libSystem)", "_open (from elsewhere)", "_open (from libSystem) extra"] {
            let report = format!("{prefix}0x0000 {import}\n");
            assert!(check_linked_imports(report.as_bytes(), RUNTIME_IMPORTS).is_err());
        }
        for import in [
            "0x0000 _open (from libSystem)",
            "0x0000 _fwrite (from elsewhere)",
            "garbage",
            "0x _fwrite (from libSystem)",
            "0x0000 _exit (from libSystem) extra",
        ] {
            assert!(check_imports(format!("{prefix}{import}\n").as_bytes()).is_err());
        }
    }

    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    #[test]
    fn reproducible_signed_artifact_and_atomic_refusals() {
        let recipe = Recipe::for_target(Target::Arm64AppleMacos).unwrap();
        let again = Recipe::for_target(Target::Arm64AppleMacos).unwrap();
        assert_eq!(recipe.digest(), again.digest());
        assert_eq!(recipe.tools(), again.tools());
        let temp = Stage::new(&std::env::temp_dir()).unwrap();
        let left = temp.0.join("left");
        let right = temp.0.join("right directory with spaces");
        let prefix =
            "#include <stdint.h>\n#include <stddef.h>\n#include <stdio.h>\n#include <string.h>";
        // Exercise implicit aggregate copies and zeroing and overlapping moves.
        let main = r#"struct big { unsigned char data[65536]; };
struct big copy_big(struct big *source) { return *source; }
struct big zero_big(void) { return (struct big){0}; }
int main(void) {
    unsigned char b[5] = {1, 2, 3, 4, 5};
    if (memmove(b + 1, b, 4) != b + 1 || b[1] != 1 || b[4] != 4) return 1;
    if (memmove(b, b + 1, 4) != b || b[0] != 1 || b[3] != 4) return 2;
    if (memmove(b, b, 5) != b || b[1] != 2 || b[4] != 4) return 3;
    if (memmove(b, b + 1, 0) != b || b[0] != 1) return 4;
    if (memset(b, 258, 2) != b || b[0] != 2 || b[1] != 2 || b[2] != 3) return 5;
    memset(b, 0, 1);
    if (b[0] != 0 || b[1] != 2) return 6;
    struct big a = zero_big();
    a.data[0] = 0x4d;
    (void)fwrite(a.data, 1, 2, stdout);
    return 37;
}
"#;
        let source = format!("{prefix}\n{main}");
        let a = build(&source, &recipe, &left).unwrap();
        let b = build(&source, &again, &right).unwrap();
        let bytes = fs::read(&a.path).unwrap();
        assert_eq!(bytes, fs::read(&b.path).unwrap());
        assert_eq!(a.digest, b.digest);
        assert_eq!(a.size, bytes.len() as u64);
        assert_eq!(a.digest, digest(DigestKind::Artifact, &bytes));
        for path in [&left, &right] {
            let path = path.as_os_str().as_encoded_bytes();
            assert!(!bytes.windows(path.len()).any(|s| s == path));
        }
        let run = Command::new(&a.path).output().unwrap();
        assert_eq!(run.status.code(), Some(37));
        assert_eq!(run.stdout, b"M\0");
        assert!(run.stderr.is_empty());
        let sig = Command::new("/usr/bin/codesign")
            .args(["-dv", "--verbose=2"])
            .arg(&a.path)
            .output()
            .unwrap();
        assert!(sig.status.success());
        assert!(String::from_utf8(sig.stderr)
            .unwrap()
            .contains("Signature=adhoc"));
        let source =
            format!("{prefix}\nextern int getpid(void); int main(void) {{return getpid();}}");
        for (invalid, expected) in [
            (&source[..], CLOSURE),
            ("#error invalid", BUILD),
            ("invalid C", BUILD),
        ] {
            let err = build(invalid, &recipe, &left).unwrap_err();
            assert_eq!(err.iter().next().unwrap().code, expected, "{err:?}");
            assert_eq!(fs::read(&a.path).unwrap(), bytes);
            assert_eq!(fs::read_dir(&left).unwrap().count(), 1);
        }
    }

    /// [0.2] Core samples through the recipe. No front end emits their nodes yet and the
    /// validator still refuses them, so each unit is emitted as `emission_tests::core02`
    /// emits its samples.
    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    mod services_profile {
        use super::*;
        use makoto_base::Span;
        use makoto_core::{
            Arg, BinOp, ConstVal, Effect, FnId, Func, IntTy, Intrinsic, LocalDecl, LocalId, LocalOrigin, Operand, Param,
            ParamMode, Pattern, Program, QName, Site, Stmt, StmtKind, SyncOp, Ty,
        };
        use makoto_validate::build::*;

        const PRINT_UINT: FnId = FnId(1);
        const PRINTLN: FnId = FnId(4);

        fn u64t() -> Ty {
            Ty::Int(IntTy::U64)
        }
        fn int(ty: IntTy, value: &str) -> Operand {
            Operand::Const(ConstVal::Int { ty, value: value.to_owned() })
        }
        fn put(x: LocalId) -> Vec<Stmt> {
            vec![call(None, PRINT_UINT, vec![Arg::Value(copy(x))]), call(None, PRINTLN, vec![])]
        }

        /// The `@builtin` record of one `Sync` instantiation, as `emission_tests::core02`
        /// declares it.
        fn sync(b: &mut ProgramBuilder, op: SyncOp, args: &[Ty]) -> FnId {
            let i = Intrinsic::Sync(op);
            let sig = op.signature(args).expect("an instantiable family");
            let locals = sig
                .params
                .iter()
                .map(|p| LocalDecl {
                    origin: LocalOrigin::Source { name: p.name.into(), shadow: 0 },
                    ty: p.ty.clone(),
                    ghost: false,
                    mutable: false,
                    span: Span::DUMMY,
                })
                .collect();
            let params = sig.params.iter().enumerate().map(|(k, p)| Param { local: LocalId(k as u32), mode: p.mode }).collect();
            let n = b.program().fns.len();
            b.add_fn(Func {
                name: QName::new(INTRINSIC_MODULE, &format!("{}#{n}", intrinsic_name(i))),
                public: true,
                test: false,
                inline_always: false,
                clear_registers: false,
                contract_cases: Vec::new(),
                params,
                ret: sig.ret,
                locals,
                requires: vec![],
                ensures: vec![],
                decreases: vec![],
                effects: i.effect().into_iter().collect(),
                body: None,
                intrinsic: Some(i),
                trait_contract: None,
                partial: false,
                span: Span::DUMMY,
            })
        }

        fn entry(mut b: ProgramBuilder, f: FnBuilder, mut body: Vec<Stmt>) -> Program {
            body.push(ret_unit());
            let id = b.add_fn(f.finish(body));
            b.set_entry(id);
            b.finish()
        }

        fn stdout(path: &Path) -> (Option<i32>, String) {
            let out = Command::new(path).output().unwrap();
            assert!(out.stderr.is_empty(), "{}", String::from_utf8_lossy(&out.stderr));
            (out.status.code(), String::from_utf8_lossy(&out.stdout).into_owned())
        }

        /// The 128-bit typedefs and the atomic operations use identifiers outside the
        /// restricted subset. The screen passes them in their slot after the local
        /// declarations, in the emitter's order, and nowhere else; the unit then builds
        /// under the closed recipe, since neither needs the runtime.
        #[test]
        fn wide_integers_and_atomics_pass_the_screen_in_their_slots_and_build_closed() {
            use BinOp::*;
            let u128t = Ty::Int(IntTy::U128);
            let mut b = ProgramBuilder::new("slots");
            let new = sync(&mut b, SyncOp::AtomicNew, &[u64t()]);
            let add = sync(&mut b, SyncOp::AtomicFetchAddWrap, &[u64t()]);
            let load = sync(&mut b, SyncOp::AtomicLoad, &[u64t()]);
            let mut f = FnBuilder::new("main", "main", Ty::Unit);
            f.uses(Effect::Io);
            let a = f.local("a", Ty::Atomic(Box::new(u64t())));
            let old = f.local("old", u64t());
            let now = f.local("now", u64t());
            let x = f.local("x", u128t.clone());
            let y = f.local("y", u128t.clone());
            let hi = f.local("hi", u128t);
            let h64 = f.local("h64", u64t());
            let body = [
                vec![
                    call(Some(a), new, vec![Arg::Value(int(IntTy::U64, "41"))]),
                    call(Some(old), add, vec![Arg::Shared(pl(a)), Arg::Value(int(IntTy::U64, "1"))]),
                    call(Some(now), load, vec![Arg::Shared(pl(a))]),
                    let_(x, use_(int(IntTy::U128, "18446744073709551615"))),
                    let_(y, bin(Add, copy(x), copy(x))),
                    let_(hi, bin(Div, copy(y), int(IntTy::U128, "18446744073709551616"))),
                    let_(h64, cast(copy(hi), IntTy::U64)),
                ],
                put(old),
                put(now),
                put(h64),
            ]
            .concat();
            let program = entry(b, f, body);
            let recipe = Recipe::for_target(Target::Arm64AppleMacos).unwrap();
            let (wide, atomics) = (crate::int128::PRELUDE, crate::tasks::ATOMIC_PRELUDE);
            for mode in [crate::Mode::Checked, crate::Mode::Release] {
                let c = crate::emit::translation_unit(&program, mode, &[], None).unwrap();
                assert!(c.contains(&format!("{wide}{atomics}")), "{mode:?}\n{c}");
                check_translation_unit(&c).unwrap_or_else(|d| panic!("{mode:?} {d:?}\n{c}"));
                // Out of order, or again after the slot: refused.
                let swapped = c.replacen(&format!("{wide}{atomics}"), &format!("{atomics}{wide}"), 1);
                assert!(check_translation_unit(&swapped).is_err(), "{mode:?}");
                assert!(check_translation_unit(&format!("{c}{atomics}")).is_err(), "{mode:?}");
                assert!(check_translation_unit(&format!("{c}{wide}")).is_err(), "{mode:?}");
                let dir = Stage::new(&std::env::temp_dir()).unwrap();
                let artifact = build(&c, &recipe, &dir.0).unwrap_or_else(|d| panic!("{mode:?} {d:?}"));
                assert_eq!(stdout(&artifact.path), (Some(0), "41\n42\n1\n".to_owned()), "{mode:?}");
            }
        }

        /// Constant-folded division cannot reveal an unexpected compiler runtime
        /// dependency. Keep both operands live through the closed link.
        #[test]
        fn wide_runtime_division_builds_closed() {
            let body = r#"static volatile mk_u128 numerator = ((mk_u128)1 << 96) + 7;
static volatile mk_u128 denominator = ((mk_u128)1 << 48) + 1;
int main(void) {
    mk_u128 a = numerator, b = denominator;
    mk_u128 q = mk_w_div(a, b, 0), r = mk_w_rem(a, b, 0);
    return q != ((mk_u128)1 << 48) - 1 || r != 8;
}
"#;
            let c = format!("{}\n{}{}{}", crate::emit::HEADER, crate::int128::PRELUDE,
                            crate::int128::helpers(body), body);
            let recipe = Recipe::for_target(Target::Arm64AppleMacos).unwrap();
            let dir = Stage::new(&std::env::temp_dir()).unwrap();
            let artifact = build(&c, &recipe, &dir.0).unwrap_or_else(|d| panic!("{d:?}"));
            assert_eq!(stdout(&artifact.path), (Some(0), String::new()));
        }

        /// A program with the `thread` effect and no host operation starts through
        /// `mk_rt_main`. Its checked host build links the runtime's units, compiles the
        /// program with stack probes, and runs four tasks on four workers. The closed
        /// recipe links no runtime, so it cannot build the unit.
        #[test]
        fn a_task_program_links_the_host_runtime_and_runs_on_its_workers() {
            let mut b = ProgramBuilder::new("tasks");
            let join = sync(&mut b, SyncOp::TaskJoin, &[u64t()]);
            let mut w = FnBuilder::new("main", "worker", u64t());
            w.uses(Effect::Thread);
            let n = w.param("n", u64t(), ParamMode::Value);
            let n1 = w.local("n1", u64t());
            let worker = b.add_fn(w.finish(vec![let_(n1, bin(BinOp::Add, copy(n), int(IntTy::U64, "1"))), ret(copy(n1))]));
            let mut f = FnBuilder::new("main", "main", Ty::Unit);
            f.uses(Effect::Io).uses(Effect::Alloc).uses(Effect::Thread);
            let task = Ty::Task(Box::new(u64t()));
            let (mut spawns, mut joins) = (Vec::new(), Vec::new());
            for k in 0..4u64 {
                let ot = f.local(&format!("ot{k}"), Ty::Option(Box::new(task.clone())));
                let h = f.local(&format!("h{k}"), task.clone());
                let done = f.local(&format!("done{k}"), u64t());
                spawns.push(Stmt { span: Span::DUMMY, site: Site(0), kind: StmtKind::Spawn { dst: ot, callee: worker, args: vec![int(IntTy::U64, &(41 + k).to_string())] } });
                joins.push(switch(
                    mov(ot),
                    vec![
                        (Pattern::Some(Some(h)), [vec![call(Some(done), join, vec![Arg::Value(mov(h))])], put(done)].concat()),
                        (Pattern::None, vec![]),
                    ],
                ));
            }
            let program = entry(b, f, [spawns, joins].concat());
            let needs = crate::HostNeeds::of_program(&program);
            assert_eq!(needs, crate::HostNeeds::thread());
            assert!(crate::profile::uses_02(&program), "stack probes follow the 0.2 profile");
            let recipe = Recipe::for_target(Target::Arm64AppleMacos).unwrap();
            let none = crate::HostPrefixes { openssl: Vec::new(), blst: Vec::new() };
            let libraries = crate::HostLibraries::measure(needs, &none).unwrap().inventoried(needs, &recipe).unwrap();
            let runtime = crate::Runtime { workers: 4, task_stack_kib: 256, max_handles: 65536 };
            let c = crate::emit::translation_unit_with(&program, crate::Mode::Checked, &[], None, &runtime).unwrap();
            assert!(c.contains("mk_rt_main(argc, argv, mk_entry, &status, UINT32_C(4), UINT32_C(256));"), "{c}");
            let dir = Stage::new(&std::env::temp_dir()).unwrap();
            let artifact = build_host_unit(&c, &program, &recipe, &libraries, &dir.0, None).unwrap_or_else(|d| panic!("{d:?}\n{c}"));
            assert_eq!(stdout(&artifact.path), (Some(0), "42\n43\n44\n45\n".to_owned()));
            let closed = build(&c, &recipe, &dir.0).unwrap_err();
            assert!(closed.iter().any(|d| d.code == BUILD), "{closed:?}");
            let measured = recipe.with_services_runtime(libraries).unwrap();
            let c = crate::emit::translation_unit_with(&program, crate::Mode::Release, &[], None, &runtime).unwrap();
            let one = build(&c, &measured, &dir.0.join("one")).unwrap();
            let two = build(&c, &measured, &dir.0.join("two")).unwrap();
            assert_eq!(fs::read(&one.path).unwrap(), fs::read(&two.path).unwrap());
            assert_eq!(stdout(&one.path), (Some(0), "42\n43\n44\n45\n".to_owned()));
        }

        /// Stack probes: a frame larger than the guard page probes each page when asked,
        /// and the 0.1 compile stays without them.
        #[test]
        fn the_generated_unit_is_compiled_with_stack_probes_only_when_asked() {
            let recipe = Recipe::for_target(Target::Arm64AppleMacos).unwrap();
            let darwin = recipe.darwin().unwrap();
            let source = "extern unsigned char sink(volatile unsigned char *p);\nunsigned char big(unsigned long i) { volatile unsigned char b[65536]; b[i & 65535u] = 1; return sink(b); }\n";
            for probes in [false, true] {
                let stage = Stage::new(&std::env::temp_dir()).unwrap();
                compile_program(&stage, source, darwin, probes).unwrap();
                let object = fs::read(stage.0.join("program.o")).unwrap();
                assert_eq!(object.windows(16).any(|w| w == b"___chkstk_darwin"), probes);
            }
        }
    }
}
