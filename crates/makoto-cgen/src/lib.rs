//! The trusted bootstrap C11 back end (Kotowari ch. 05 §7).
//! Package compilation enters through `kamotsu::compiler::check`. It passes a
//! proof-admitted package to `kamotsu::native::emit`. The low-level Core routines
//! in this crate also serve the backend's differential tests.
//!
//! An executable Core program is a binary package with a `main::main` entry.
//! Ghost code is erased. A checked fault writes its statement obligation ID and
//! package-relative byte span to stderr. Its process status is 101 (bounds), 102
//! (overflow), 103 (div_zero), 104 (shift), or 105 (unreachable). A program
//! returning a u8 can also return any of these bytes normally.
mod accumulators;
mod byte_scan;
mod call_results;
mod copy_crc;
mod counted_calls;
mod constant_tables;
mod crc16;
mod crc_loop;
mod drop_glue;
mod emit;
mod executable_identity;
mod bigint;
mod int128;
mod integer;
mod layout;
mod literal_inputs;
pub mod metal;
mod fixed_indices;
mod host_libraries;
mod parallel_loops;
mod predicate_reuse;
mod profile;
mod projected_calls;
mod range_checks;
mod sha256;
pub mod target;
mod tasks;
mod test_world;
pub use test_world::TestWorld;
pub mod recipe;
mod utf8_words;
mod walk;
#[cfg(test)]
mod emission_tests;
#[cfg(all(test, windows))]
#[path = "../tests/support/windows_clang.rs"]
mod windows_clang;

pub use emit::{public_symbol, qualify_library_types};
pub use host_libraries::{HostLibraries, HostLibrary, HostNeeds, HostPrefixes};
pub use tasks::Runtime;
pub use recipe::{
    build, build_checked_host, generated_c_digest, Artifact, Recipe, Target, ToolIdentities, ToolIdentity,
};

use makoto_base::{Diagnostic, Diagnostics, Span};
use makoto_core::Program;
use std::collections::BTreeSet;

/// Whether executable fault sites report their obligation at runtime.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    Checked,
    /// The compiler has discharged the obligations that justify erasing runtime checks.
    Release,
}

/// Check Core well-formedness and emit the complete C translation unit in Core order.
/// The shared validator establishes the provenance of every checked subscript,
/// the initialization of slots and the exclusivity of mutable references.
pub fn emit_c(program: &Program, mode: Mode) -> Result<String, Diagnostics> {
    emit_c_for_target(program, mode, target::Target::Portable)
}

/// Emit C using a deterministic scheduling model, without changing the ABI.
pub fn emit_c_for_target(program: &Program, mode: Mode, target: target::Target) -> Result<String, Diagnostics> {
    emit_c_with_runtime_for_target(program, mode, &Runtime::default(), target)
}

/// [0.2] As [`emit_c`], with the manifest's `[runtime]` values (`kotowari/05-toolchain.md`
/// §11.1) compiled into the `main` of a program that runs under the host runtime. Every other
/// program gets exactly the output of [`emit_c`].
pub fn emit_c_with_runtime(program: &Program, mode: Mode, runtime: &Runtime) -> Result<String, Diagnostics> {
    emit_c_with_runtime_for_target(program, mode, runtime, target::Target::Portable)
}

pub fn emit_c_with_runtime_for_target(
    program: &Program, mode: Mode, runtime: &Runtime, target: target::Target,
) -> Result<String, Diagnostics> {
    emit_program(program, mode, &[], runtime, None, target)
}

/// Emit one checked test executable. Each invocation runs exactly one parameterless
/// harness selected by its decimal index, so output, process state and faults stay isolated.
pub fn emit_test_suite(program: &Program, cases: &[makoto_core::FnId]) -> Result<String, Diagnostics> {
    emit_test_suite_with_runtime(program, cases, &Runtime::default())
}

/// [0.2] As [`emit_test_suite`], with the manifest's `[runtime]` values compiled into the
/// `main` of a suite that runs under the host runtime. Every other suite gets exactly the
/// output of [`emit_test_suite`].
pub fn emit_test_suite_with_runtime(
    program: &Program,
    cases: &[makoto_core::FnId],
    runtime: &Runtime,
) -> Result<String, Diagnostics> {
    emit_checked_suite(program, cases, runtime, None)
}

fn emit_checked_suite(
    program: &Program,
    cases: &[makoto_core::FnId],
    runtime: &Runtime,
    world: Option<TestWorld<'_>>,
) -> Result<String, Diagnostics> {
    if cases.is_empty() || cases.iter().any(|id| {
        program.fns.get(id.index()).is_none_or(|f| {
            !f.params.is_empty() || !f.requires.is_empty() || f.intrinsic.is_some() || f.ret != makoto_core::Ty::Unit
        })
    }) {
        return Err(diagnostics([bad_core(Span::DUMMY, "expected nonempty list of parameterless unit test harnesses")]));
    }
    emit_program(program, Mode::Checked, cases, runtime, world, target::Target::Portable)
}

fn emit_program(
    program: &Program,
    mode: Mode,
    cases: &[makoto_core::FnId],
    runtime: &Runtime,
    world: Option<TestWorld<'_>>,
    target: target::Target,
) -> Result<String, Diagnostics> {
    if program.entry.is_none() {
        return Err(diagnostics([unsupported(Span::DUMMY, "library packages")]));
    }
    validate_native(makoto_validate::validate(program))?;
    emit::translation_unit_inner(program, mode, cases, None, runtime, world, target).map_err(|error| diagnostics([error]))
}

/// Emit a C11 translation unit or header for the public interface of a proved source library.
pub fn emit_library(program: &Program, mode: Mode, modules: &BTreeSet<String>, header: bool) -> Result<String, Diagnostics> {
    // The source-library frontend supplies its private synthetic main in the
    // checked Core. Apply every ordinary validator rule before exposing functions.
    validate_native(makoto_validate::validate(program))?;
    let generated = if header {
        emit::library_header(program, modules)
    } else {
        emit::translation_unit(program, mode, &[], Some(modules))
    };
    generated.map_err(|error| diagnostics([error]))
}

/// Optional accelerator helpers belong to the same validated program as the C ABI.
pub struct LibraryBundle {
    pub source: String,
    pub header: String,
    /// Optional inlinable Rust definitions keyed by their public C symbols.
    pub rust_inline: std::collections::BTreeMap<String, String>,
    pub arm64: Option<String>,
    pub metal: Option<String>,
}

pub fn emit_library_bundle(
    program: &Program, mode: Mode, modules: &BTreeSet<String>, tune: target::Target,
) -> Result<LibraryBundle, Diagnostics> {
    let (source, header) = emit_library_pair_for_target(program, mode, modules, tune)?;
    Ok(LibraryBundle {
        source, header,
        rust_inline: emit::rust_inline::definitions(program, mode, modules),
        arm64: target::Target::Arm64.sha256_kernel(program, mode),
        metal: target::Target::Metal.sha256_kernel(program, mode),
    })
}

/// Emit a matching implementation and header after validating the same Core once.
pub fn emit_library_pair(program: &Program, mode: Mode, modules: &BTreeSet<String>) -> Result<(String, String), Diagnostics> {
    emit_library_pair_for_target(program, mode, modules, target::Target::Portable)
}

/// Schedule the implementation for a consumer while keeping the public ABI unchanged.
pub fn emit_library_pair_for_target(
    program: &Program, mode: Mode, modules: &BTreeSet<String>, target: target::Target,
) -> Result<(String, String), Diagnostics> {
    validate_native(makoto_validate::validate(program))?;
    let source = emit::translation_unit_inner(
        program, mode, &[], Some(modules), &Runtime::default(), None, target,
    ).map_err(|e| diagnostics([e]))?;
    let header = emit::library_header(program, modules).map_err(|e| diagnostics([e]))?;
    Ok((source, header))
}

/// The Windows provider must be explicitly selected for the native host.
/// The recipe measures all linked inputs before it can be used.
pub fn check_target(program: &Program, target: Target) -> Result<(), Diagnostics> {
    check_target_with_provider(program, target, std::env::var_os("MAKOTO_WINDOWS_CRYPTO").is_some())
}

fn check_target_with_provider(program: &Program, target: Target, configured: bool) -> Result<(), Diagnostics> {
    let needs = HostNeeds::of_program(program);
    if target.is_windows() && (needs.crypto() || needs.tls())
        && (Target::native() != Some(target) || !configured) {
        return Err(diagnostics([Diagnostic::error(
            C_NO_HOST_RUNTIME, Span::DUMMY,
            "Windows TLS and crypto require a matching native MAKOTO_WINDOWS_CRYPTO provider",
        )]));
    }
    Ok(())
}

fn validate_native(validation: Result<(), Vec<Diagnostic>>) -> Result<(), Diagnostics> {
    validation.map_err(|errors| {
        use makoto_validate::validate::{E_CALL_GRAPH, E_TYPE_FORMATION};
        diagnostics(errors.into_iter().map(|error| match error.code.as_str() {
            E_TYPE_FORMATION => {
                error.with_note("this type in this position is not supported in 0.1")
            }
            E_CALL_GRAPH => error.with_note("this call structure is not supported in 0.1"),
            _ => error,
        }))
    })
}

type GenResult<T> = Result<T, Diagnostic>;

fn diagnostics(items: impl IntoIterator<Item = Diagnostic>) -> Diagnostics {
    let mut errors = Diagnostics::new();
    for error in items {
        errors.push(error);
    }
    errors
}

/// C0101 — malformed executable Core or an invalid 0.1 binary entry point.
fn bad_core(span: Span, message: &str) -> Diagnostic {
    Diagnostic::error("C0101", span, message)
}

/// C0102 — the requested representation lies outside the 0.1 executable profile.
fn unsupported(span: Span, feature: &str) -> Diagnostic {
    Diagnostic::error("C0102", span, format!("{feature}: not supported in 0.1"))
}

/// [0.2] C0720 — a `u128` or `i128` value on a recipe whose C compiler has no 128-bit
/// integer type (`kotowari/05-toolchain.md` §11.7).
pub const C_WIDE_INT_RECIPE: &str = "C0720";
/// [0.2] C0721 - the selected target lacks a required host runtime component.
pub const C_NO_HOST_RUNTIME: &str = "C0721";
/// [0.2] C0722 — `emit-c --library` refuses to export a generic or partial function, a
/// function with an effect other than `io` and `alloc`, or a function with a heap-typed
/// parameter (ch. 05 §11.3, §11.9).
pub const C_REFUSED_EXPORT: &str = "C0722";
