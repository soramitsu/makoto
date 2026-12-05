//! Native recipe `cc-macos-arm64/1` (Kotowari 05 §7.3).
//!
//! Apple clang compiles a single generated unit. Apple's linker uses LC_MAIN and signs the
//! image ad hoc itself. There are no startup objects, response files or shell commands.
//! The SDK identity covers the generated prelude's transitive headers, SDK settings and
//! libSystem link stubs. The runtime loader and the running OS remain environment assumptions.
//!
//! The only allowed dynamic library is libSystem. Its only allowed imports are Darwin's
//! stream, termination, memory and synchronous parallel-loop operations in IMPORTS.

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
pub const RECIPE_ID: &str = "cc-macos-arm64/1";
pub const TARGET_NAME: &str = "arm64-apple-macos";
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
    "_fputs",
    "_free",
    "_fwrite",
    "_memcpy",
    "_memmove",
    "_memset",
];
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

/// C0710 — the locally selected native toolchain or SDK cannot supply the recipe.
const ENV: &str = "C0710";
/// C0711 — creating, reading, or publishing a native build file failed.
pub(crate) const IO: &str = "C0711";
/// C0712 — the compiler or linker failed, or a build input differs from the recipe.
pub(crate) const BUILD: &str = "C0712";
/// C0713 — the linked import inventory is missing, malformed, or outside the runtime set.
const CLOSURE: &str = "C0713";

pub(crate) fn diagnostic(code: &str, message: &str) -> Diagnostics {
    let mut errors = Diagnostics::new();
    errors.error(code, Span::DUMMY, message);
    errors
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Target {
    Arm64AppleMacos,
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
    /// Digest of Apple's dyld_info, the program which reads the final loader import tables.
    pub inspector: Digest,
}

/// Opaque verifier-selected recipe. Nothing in a package or Ofuda can supply executable
/// paths, flags, environment variables, include paths or linker arguments.
#[derive(Clone)]
pub struct Recipe {
    tools: ToolIdentities,
    digest: Digest,
    resource: PathBuf,
    tool_libraries: BTreeMap<&'static str, Digest>,
    inputs: BTreeMap<PathBuf, Digest>,
}

impl std::fmt::Debug for Recipe {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Recipe")
            .field("id", &self.id())
            .field("digest", &self.digest)
            .field("tools", &self.tools)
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
    let err = || diagnostic(ENV, "unrecognized Apple clang resource directory");
    let output = command("clang")
        .args(["--no-default-config", "-print-resource-dir"])
        .output()
        .map_err(|_| err())?;
    let raw = std::str::from_utf8(&output.stdout)
        .map_err(|_| err())?
        .trim();
    let path = PathBuf::from(raw);
    let parent = Path::new(DEVELOPER).join(TOOLCHAIN).join("lib/clang");
    if !output.status.success()
        || path.parent() != Some(parent.as_path())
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
        let value = file_digest(&path)?;
        logical.insert(format!("{prefix}/{name}"), value.to_string());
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
    /// Select and identify the stage-S0 template in the local Xcode installation.
    pub fn for_target(target: Target) -> Result<Self, Diagnostics> {
        match target {
            Target::Arm64AppleMacos if !cfg!(all(target_os = "macos", target_arch = "aarch64")) => {
                return Err(diagnostic(
                    ENV,
                    "arm64-apple-macos native tools are unavailable on this host",
                ));
            }
            Target::Arm64AppleMacos => {}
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
        object["id"] = RECIPE_ID.into();
        object["target"] = TARGET_NAME.into();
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
            tools,
            digest: digest(DigestKind::Recipe, bytes.as_bytes()),
            resource,
            tool_libraries,
            inputs,
        })
    }

    pub fn digest(&self) -> Digest {
        self.digest
    }
    pub fn id(&self) -> &'static str {
        RECIPE_ID
    }
    pub fn tools(&self) -> &ToolIdentities {
        &self.tools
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
            let mut builder = fs::DirBuilder::new();
            #[cfg(unix)]
            {
                use std::os::unix::fs::DirBuilderExt;
                builder.mode(0o700);
            }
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
    Ok(output.stdout)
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
// (0x11) and outputs (0x40) are not inputs.
fn link_inputs(bytes: &[u8], object: &Path) -> Result<BTreeSet<PathBuf>, Diagnostics> {
    let err = || diagnostic(BUILD, "unrecognized linker dependency inventory");
    let mut rest = bytes;
    let mut paths = BTreeSet::new();
    let mut saw_object = false;
    let mut saw_version = false;
    while let Some((&op, data)) = rest.split_first() {
        let end = data.iter().position(|b| *b == 0).ok_or_else(err)?;
        let name = std::str::from_utf8(&data[..end]).map_err(|_| err())?;
        rest = &data[end + 1..];
        match op {
            0x00 if !saw_version && name.starts_with("@(#)PROGRAM:ld PROJECT:") => {
                saw_version = true
            }
            0x10 if Path::new(name) == object => saw_object = true,
            0x10 => {
                paths.insert(PathBuf::from(name));
            }
            0x11 | 0x40 => {}
            _ => return Err(err()),
        }
    }
    if !saw_version || !saw_object || !paths.contains(&sdk().join("usr/lib/libSystem.tbd")) {
        return Err(err());
    }
    Ok(paths)
}

fn check_imports(bytes: &[u8]) -> Result<(), Diagnostics> {
    let err = || diagnostic(CLOSURE, "unrecognized linked import inventory");
    let text = std::str::from_utf8(bytes).map_err(|_| err())?;
    let mut lines = text.lines().map(str::trim);
    for expected in [
        "program [arm64]:",
        "-linked_dylibs:",
        "attributes       load path",
        "/usr/lib/libSystem.B.dylib",
        "-imports:",
    ] {
        if lines.next() != Some(expected) {
            return Err(err());
        }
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
        if !IMPORTS.contains(name) {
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
    for word in source.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')) {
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
    let stage = Stage::new(out_dir)?;
    fs::write(stage.0.join("program.c"), c_source)
        .map_err(|_| diagnostic(IO, "could not write generated C in the build stage"))?;
    let mut cc = command("clang");
    substitute(
        &mut cc,
        CC_ARGS,
        &recipe.resource,
        &recipe.tools.sdk.version,
    );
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
    check_inputs(&recipe.inputs, headers)?;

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
    check_inputs(&recipe.inputs, link_inputs(&depfile, &object)?)?;

    let report = run(
        command("dyld_info").args(INSPECT),
        &stage.0,
        CLOSURE,
        "could not inspect linked import inventory",
    )?;
    check_imports(&report)?;
    publish(&stage, out_dir, c_source)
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


/// Whether a checked host compile may have read `path`: the staged source, a staged copy
/// of a measured host library, or a file below one of `roots` (the recipe's SDK and the
/// compiler's own headers). Below a root only plain components are accepted: a `..`
/// there names a file outside the root, which a comparison of leading components
/// alone would still accept.
fn host_header_allowed(path: &Path, source: &str, roots: &[&Path]) -> bool {
    let plain = |p: &Path| p.components().all(|c| matches!(c, std::path::Component::Normal(_)));
    if path.is_relative() {
        return plain(path) && (path.starts_with("host-libs") || path == Path::new(source));
    }
    roots.iter().any(|root| path.strip_prefix(root).is_ok_and(plain))
}

/// Decide which paths a checked host compile may have read. Every path is the staged
/// source, a staged copy of a measured host library, or a header of the recipe's SDK or
/// compiler. An installed prefix, or any other directory, is refused.
fn check_host_headers(stage: &Stage, depfile: &str, source: &str, recipe: &Recipe) -> Result<(), Diagnostics> {
    let bytes = fs::read(stage.0.join(depfile))
        .map_err(|_| diagnostic(IO, "could not read compiler dependency inventory"))?;
    let sdk = sdk();
    let mut saw_source = false;
    for path in header_paths(&bytes)? {
        saw_source |= path == Path::new(source);
        if !host_header_allowed(&path, source, &[&sdk, &recipe.resource]) {
            return Err(diagnostic(
                BUILD,
                &format!(
                    "the checked host build read {}, which is outside the measured host libraries, the SDK and the compiler",
                    path.display()
                ),
            ));
        }
    }
    if !saw_source {
        return Err(diagnostic(BUILD, "missing checked host source in compiler inventory"));
    }
    Ok(())
}

/// Build only well-formed Core with checked OS calls, through the native host ABI.
/// This development path uses system services and the installed libraries measured in
/// `libraries`; it does not produce a release or a replayable closed-recipe record.
///
/// The compiler and the linker are given no installed prefix. The measured headers and
/// static archives are copied into the private stage, each copy is checked against its
/// measured digest, and the executable holds the archive code it was linked with.
pub fn build_checked_host(
    program: &makoto_core::Program,
    cases: &[makoto_core::FnId],
    recipe: &Recipe,
    libraries: &crate::HostLibraries,
    out_dir: &Path,
) -> Result<Artifact, Diagnostics> {
    let needs = crate::HostNeeds::of_program(program);
    let c = if cases.is_empty() { crate::emit_c(program, crate::Mode::Checked)? }
            else { crate::emit_test_suite(program, cases)? };
    check_translation_unit(&c)?;
    let stage = Stage::new(out_dir)?;
    let staged = libraries.stage(needs, &stage.0)?;
    let library = |name: &str| staged.get(name).cloned()
        .ok_or_else(|| diagnostic(BUILD, "a host library of the checked host build was not staged"));
    let write = |name: &str, data: &str| fs::write(stage.0.join(name), data)
        .map_err(|_| diagnostic(IO, "could not stage checked host sources"));
    write("program.c", &c)?;
    write("host.c", include_str!("host_io.c"))?;
    let mut sources = vec![("program.c", "program.o"), ("host.c", "host.o")];
    if needs.crypto {
        write("host_crypto.c", include_str!("host_crypto.c"))?;
        sources.push(("host_crypto.c", "host_crypto.o"));
    }
    for &(source, obj) in &sources {
        let mut cc = command("clang");
        substitute(&mut cc, CC_ARGS, &recipe.resource, &recipe.tools.sdk.version);
        if source == "host.c" && needs.tls { cc.arg("-DMK_TLS"); }
        if source != "program.c" && (needs.crypto || needs.tls) {
            cc.arg("-I").arg(library("openssl")?.join("include"));
        }
        if source == "host_crypto.c" && needs.bls {
            cc.arg("-DMK_BLS").arg("-I").arg(library("blst")?.join("include"));
        }
        let depfile = format!("{obj}.d");
        cc.args(["-MD", "-MF", &depfile, "-MT", "program.o", "-c", source, "-o", obj]);
        run(&mut cc, &stage.0, BUILD, "could not compile checked native host program")?;
        check_host_headers(&stage, &depfile, source, recipe)?;
    }
    let mut link = command("clang");
    link.args(["--no-default-config", "-target", "arm64-apple-macos14.0", "-isysroot"])
        .arg(sdk()).args(["-Wl,-dead_strip", "-o", "program"]);
    for &(_, obj) in &sources { link.arg(obj); }
    if needs.tls { link.arg(library("openssl")?.join("lib/libssl.a")); }
    if needs.crypto || needs.tls { link.arg(library("openssl")?.join("lib/libcrypto.a")); }
    if needs.bls { link.arg(library("blst")?.join("lib/libblst.a")); }
    run(&mut link, &stage.0, BUILD, "could not link checked native host program")?;
    publish(&stage, out_dir, &c)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_checked_host_compile_reads_only_the_stage_the_sdk_and_the_compiler() {
        let sdk = Path::new("/tools/SDKs/MacOSX.sdk");
        let resource = Path::new("/tools/usr/bin/../lib/clang/17");
        let allowed = |path: &str| host_header_allowed(Path::new(path), "program.c", &[sdk, resource]);
        for path in [
            "program.c",
            "host-libs/openssl/include/openssl/evp.h",
            "host-libs/blst/include/blst.h",
            "/tools/SDKs/MacOSX.sdk/usr/include/sys/socket.h",
            // The recipe's own spelling of a root may hold `..`; what follows it may not.
            "/tools/usr/bin/../lib/clang/17/include/stdint.h",
        ] {
            assert!(allowed(path), "{path}");
        }
        for path in [
            // An installed prefix, the working directory and other staged files.
            "/opt/homebrew/opt/openssl@3/include/openssl/evp.h",
            "/usr/local/include/blst.h",
            "other.h",
            "host_io.h",
            // A path that begins inside a root and leaves it.
            "/tools/SDKs/MacOSX.sdk/../../../tmp/x.h",
            "/tools/SDKs/MacOSX.sdk/usr/include/../../../../tmp/x.h",
            "/tools/usr/bin/../lib/clang/17/../../../../tmp/x.h",
            "host-libs/../x.h",
            "host-libs/openssl/../../../x.h",
            "./program.c",
            "/tools/SDKs/MacOSX.sdk.other/usr/include/x.h",
        ] {
            assert!(!allowed(path), "{path}");
        }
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
        for malformed in [&b""[..], b"\x10missing-terminator", b"\x55unknown-record\0"] {
            assert!(link_inputs(malformed, Path::new("program.o")).is_err());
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
}
