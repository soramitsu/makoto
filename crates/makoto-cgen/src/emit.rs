//! Statement-oriented translation of the executable portion of Core.
#[path = "boolean.rs"]
mod boolean;
#[path = "checked_add.rs"]
mod checked_add;
#[path = "checked_scale.rs"]
mod checked_scale;
#[path = "bit_width.rs"]
mod bit_width;
#[path = "integer_count.rs"]
mod integer_count;
pub(crate) use integer_count::is_grouped_count;
#[path = "slice_sum.rs"]
mod slice_sum;
#[path = "slice_compare.rs"]
mod slice_compare;
#[path = "lexicographic.rs"]
mod lexicographic;
#[path = "stream_prefix.rs"]
mod stream_prefix;
#[path = "cursor_bounds.rs"]
mod cursor_bounds;
#[path = "rust_inline.rs"]
pub(crate) mod rust_inline;
#[path = "emit_02.rs"]
mod emit_02;
#[path = "fold_stack.rs"]
mod fold_stack;

use crate::copy_crc::{Path, Route, Routes};
use crate::integer::{self, Operation};
use crate::layout::Layout;
use crate::sha256::Block as ShaBlock;
use crate::{bad_core, unsupported, GenResult, Mode};
use makoto_base::Span;
use makoto_core::*;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

pub(crate) const INLINE_ALWAYS: &str = "static inline __attribute__((always_inline)) ";
/// [0.2] The storage of a `#[clear_registers]` function (D-212): never inlined, so it keeps
/// its own returns; no tail calls, so every exit is a return of its own (a tail call would
/// clear before the callee runs and let the callee return to the caller uncleared); and each
/// return clears every caller-saved register that does not carry the result (clang's
/// `zero_call_used_regs("all")`, general and vector registers).
pub(crate) const CLEAR_REGISTERS: &str =
    "static __attribute__((noinline, disable_tail_calls, zero_call_used_regs(\"all\"))) ";
/// [0.2] Emitted after the other preludes by a unit with a `#[clear_registers]` function. A C
/// compiler other than clang, one without either attribute, or a target other than x86-64 and
/// AArch64 (where clang accepts the attribute and may clear nothing, as it does for 32-bit
/// ARM) stops the build instead of dropping the clearing silently.
pub(crate) const CLEAR_REGISTERS_GUARD: &str = r##"#if !defined(__clang__) || !defined(__has_attribute) || !(defined(__x86_64__) || defined(__aarch64__))
#error "#[clear_registers] needs clang on an x86-64 or AArch64 target"
#elif !__has_attribute(zero_call_used_regs) || !__has_attribute(disable_tail_calls)
#error "#[clear_registers] needs a clang with zero_call_used_regs and disable_tail_calls"
#endif
"##;
pub(crate) const MAIN_WITH_ARGS: &str = "int main(int argc, char **argv)";

pub(crate) const LOCAL_DECLARATIONS: &str = r#"#if defined(__clang__) || defined(__GNUC__)
#define MK_UNUSED_LOCAL __attribute__((unused))
#else
#define MK_UNUSED_LOCAL
#endif
"#;

pub(crate) const HEADER: &str = r#"/* Generated from Makoto Core. */
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <limits.h>
#include <string.h>
_Static_assert(CHAR_BIT == 8 && UCHAR_MAX == 255, "byte width");
_Static_assert(sizeof(uint8_t) == 1 && sizeof(uint16_t) == 2 &&
               sizeof(uint32_t) == 4 && sizeof(uint64_t) == 8, "word widths");
_Static_assert(INT64_MIN == -INT64_MAX - 1, "signed interpretation");
_Static_assert(sizeof(unsigned int) <= sizeof(uint64_t), "unsigned arithmetic promotions");
_Static_assert(sizeof(void *) == 8 && sizeof(uintptr_t) == 8 &&
               sizeof(size_t) == 8, "target pointer and length widths");
"#;

// A standalone entry owns stdin across all its calls. Use the SDK's stdio
// buffer so an interactive read can return as soon as the next byte arrives.
pub(crate) const OWNED_STDIN: &str = r#"#if defined(__APPLE__) && defined(getc_unlocked)
#define MK_STDIN_LOCK() flockfile(stdin)
#define MK_STDIN_BYTE() getc_unlocked(stdin)
#define MK_STDIN_UNLOCK() funlockfile(stdin)
#else
#define MK_STDIN_LOCK() ((void)0)
#define MK_STDIN_BYTE() fgetc(stdin)
#define MK_STDIN_UNLOCK() ((void)0)
#endif
"#;

const CHECKED_FAULT: &str = r#"static _Noreturn void mk_checked_fault(const char *message, size_t length, int status) {
    (void)fwrite(message, 1, length, stderr);
    exit(status);
}
"#;

const DECIMAL_PAIRS: &str = r#"static void mk_decimal_pair(unsigned char *out, unsigned pair) {
    static const unsigned char pairs[] =
        "00010203040506070809" "10111213141516171819" "20212223242526272829"
        "30313233343536373839" "40414243444546474849" "50515253545556575859"
        "60616263646566676869" "70717273747576777879" "80818283848586878889"
        "90919293949596979899";
    /* Console bytes are ASCII even with a different C execution character set. */
    out[0] = (unsigned char)(0x30u + (pairs[2u * pair] - (unsigned char)'0'));
    out[1] = (unsigned char)(0x30u + (pairs[2u * pair + 1u] - (unsigned char)'0'));
}
"#;

const DECIMAL_DIGITS: &str = r#"    while (magnitude >= UINT64_C(100)) {
        i -= 2;
        mk_decimal_pair(bytes + i, (unsigned)(magnitude % UINT64_C(100)));
        magnitude /= UINT64_C(100);
    }
    if (magnitude >= UINT64_C(10)) {
        i -= 2;
        mk_decimal_pair(bytes + i, (unsigned)magnitude);
    } else {
        bytes[--i] = (unsigned char)(0x30u + magnitude);
    }
    if (negative) bytes[--i] = 0x2d;
    (void)fwrite(bytes + i, 1, sizeof bytes - i, stdout);
}
"#;

#[derive(Default)]
struct DecimalOutput {
    plain: bool,
    with_byte: bool,
}

impl DecimalOutput {
    fn prelude(&self) -> String {
        let mut out = String::new();
        if self.plain || self.with_byte {
            out.push_str(DECIMAL_PAIRS);
        }
        if self.plain {
            out.push_str(r#"
static void mk_decimal(uint64_t magnitude, uint8_t negative) {
    unsigned char bytes[21];
    size_t i = sizeof bytes;
"#);
            out.push_str(DECIMAL_DIGITS);
        }
        if self.with_byte {
            out.push_str(r#"
static void mk_decimal_byte(uint64_t magnitude, uint8_t negative, unsigned char byte) {
    unsigned char bytes[22];
    size_t i = sizeof bytes;
    bytes[--i] = byte;
"#);
            out.push_str(DECIMAL_DIGITS);
        }
        out
    }
}

#[derive(Default)]
struct Code {
    text: String,
    depth: usize,
    reads_owned_stdin: bool,
}

impl Code {
    fn line(&mut self, line: impl AsRef<str>) {
        for _ in 0..self.depth {
            self.text.push_str("    ");
        }
        self.text.push_str(line.as_ref());
        self.text.push('\n');
    }
    fn begin(&mut self, prefix: &str) {
        self.line(format!("{prefix} {{"));
        self.depth += 1;
    }
    /// Begin a block that only limits the scope of its names.
    fn open(&mut self) {
        self.line("{");
        self.depth += 1;
    }
    fn lines(&mut self, text: &str) {
        text.lines().for_each(|line| self.line(line));
    }
    fn end(&mut self) {
        self.depth -= 1;
        self.line("}");
    }
}

pub(crate) fn translation_unit(program: &Program, mode: Mode, cases: &[FnId], library: Option<&BTreeSet<String>>) -> GenResult<String> {
    translation_unit_with(program, mode, cases, library, &crate::Runtime::default())
}

/// [0.2] As [`translation_unit`], with the manifest's `[runtime]` values for a program whose
/// entry runs under `mk_rt_main`.
pub(crate) fn translation_unit_with(
    program: &Program,
    mode: Mode,
    cases: &[FnId],
    library: Option<&BTreeSet<String>>,
    runtime: &crate::Runtime,
) -> GenResult<String> {
    translation_unit_inner(program, mode, cases, library, runtime, None, crate::target::Target::Portable)
}

pub(super) fn translation_unit_inner(
    program: &Program,
    mode: Mode,
    cases: &[FnId],
    library: Option<&BTreeSet<String>>,
    runtime: &crate::Runtime,
    world: Option<crate::TestWorld<'_>>,
    target: crate::target::Target,
) -> GenResult<String> {
    if world.is_some() && (mode != Mode::Checked || cases.is_empty() || library.is_some()) {
        return Err(bad_core(Span::DUMMY, "a test world requires a checked suite"));
    }
    if program.files.iter().any(|path| {
        path.is_empty()
            || path.contains('\\')
            || path.split('/').any(|part| matches!(part, "" | "." | ".."))
    }) {
        return Err(bad_core(
            Span::DUMMY,
            "expected package-relative Core file paths",
        ));
    }
    if let Some(modules) = library {
        for (_, func) in public_functions(program, modules) {
            refuse_export(program, func)?;
        }
    }
    // [0.2] A program with a 0.2 construct takes the 0.2 paths; every other program is
    // emitted by exactly the 0.1 paths. The release analyses below were qualified for 0.1
    // shapes only and are disabled for 0.2 programs.
    let profile_02 = crate::profile::uses_02(program);
    let mut layout = Layout::new(program);
    layout.restrict = profile_02;
    let mut declarations = String::new();
    let mut table_pool = crate::constant_tables::Pool::default();
    let table_bindings: Vec<_> = program
        .fns
        .iter()
        .map(|f| if profile_02 && crate::profile::func_02(f) { Default::default() } else { table_pool.bind(f) })
        .collect();
    let mut host_ops = BTreeSet::new();
    for f in &program.fns {
        if let Some(Intrinsic::Host(op)) = f.intrinsic {
            if op.needs_external_runtime() {
                host_ops.insert(op);
            } else {
                declarations.push_str(
                    "static int64_t mk_os_wipe(volatile uint8_t *data, uint64_t len) {\n    for (uint64_t i = 0; i < len; ++i) data[i] = 0;\n    return 0;\n}\n",
                );
            }
        }
    }
    // [0.2] A 0.2 program with a host effect or `thread` runs under the host runtime's
    // `mk_rt_main`, in checked and release builds alike.
    let captures_env = program.fns.iter().any(|f| f.intrinsic == Some(Intrinsic::Heap(HeapOp::VecEnvCopy)));
    let has_host = captures_env || !host_ops.is_empty();
    let parks = program.fns.iter().any(|f| f.intrinsic == Some(Intrinsic::Sync(SyncOp::TaskPark)));
    let inputs = world.filter(|_| parks || captures_env || host_ops.iter().copied().any(crate::test_world::supplied));
    // Even after env_clear, Windows on ARM can add PROCESSOR_ARCHITECTURE
    // to a child. Neither that nor the harness selector belongs to the
    // interpreter's default process inputs. Keep real scheduling, clocks
    // and random sources unless the caller supplied a complete world.
    let test_process = cfg!(windows) && !cases.is_empty() && mode == Mode::Checked
        && (captures_env || host_ops.contains(&HostOp::EnvGet) || host_ops.contains(&HostOp::Arg));
    if let Some(w) = inputs {
        w.emit(&mut declarations);
    } else if test_process {
        crate::TestWorld {
            env: &Default::default(), args: &[], steady_ms: &[], unix_ms: &[], random: &[],
        }.emit(&mut declarations);
    }
    if captures_env {
        declarations.push_str("extern int64_t mk_vec_env_copy(uint8_t *, uint64_t, uint64_t *);\n");
    }
    if program.fns.iter().any(|f| f.intrinsic == Some(Intrinsic::Heap(HeapOp::EnvLookup))) {
        declarations.push_str(include_str!("env_lookup.h"));
    }
    let threads = profile_02 && crate::profile::uses_thread(program);
    let runtime_main = profile_02 && library.is_none() && (threads || has_host);
    if library.is_some() && threads {
        return Err(unsupported(Span::DUMMY, "native library using tasks, locks or atomics of the host runtime"));
    }
    if has_host {
        if mode != Mode::Checked && !runtime_main { return Err(unsupported(Span::DUMMY, "native host calls require checked execution")); }
        if !runtime_main { declarations.push_str("extern void mk_os_init(int, char **);\n"); }
        for op in &host_ops {
            writeln!(declarations, "{}", host_declaration(*op)).expect("String write");
        }
    }
    // Library callers, host operations and test harnesses may share stdin.
    let standalone = library.is_none() && !has_host && cases.is_empty() && !runtime_main;
    let mut code = Code::default();
    let mut decimal = DecimalOutput::default();
    let mut needs_checked_fault = false;
    let mut kernels = crate::parallel_loops::Kernels::default();
    let reuse = if profile_02 {
        crate::predicate_reuse::Reuse::none(program)
    } else {
        crate::predicate_reuse::Reuse::analyze(program)
    };
    if (0..program.fns.len()).any(|i| !reuse.slots(i).is_empty()) {
        declarations.push_str("typedef struct { uint8_t ready, value; } mk_predicate_cache;\n");
    }
    let checksums: Vec<_> = program
        .fns
        .iter()
        .map(|f| if profile_02 { None } else { crate::crc_loop::recognize(f) })
        .collect();
    let mut needs_utf8 = false;
    let mut needs_crc16 = false;
    let mut needs_sha256 = false;
    let compressors: Vec<_> = (0..program.fns.len())
        .map(|i| {
            if !profile_02 && mode == Mode::Release {
                crate::sha256::block(program, FnId(i as u32))
            } else {
                None
            }
        })
        .collect();
    let mut needs_unroll = false;
    let mut grouped_locals = false;
    let counted = (!profile_02 && mode == Mode::Release).then(|| crate::counted_calls::infer(program));
    let accumulators = (!profile_02 && mode == Mode::Release).then(|| crate::accumulators::infer(program));
    let projections = if !profile_02 && mode == Mode::Release {
        crate::projected_calls::Plan::analyze(program, &reuse)
    } else {
        Default::default()
    };
    // With no recognised checksum (always so for a 0.2 program) this finds no route.
    let routes = Routes::analyze(program, &checksums, &reuse, mode);
    let mut extra = emit_02::Extra::default();
    let mut requested = BTreeSet::new();
    let mut emitted = BTreeSet::new();
    let mut ordinary_ids = 0..program.fns.len();
    loop {
        let (index, route) = if let Some(i) = ordinary_ids.next() {
            (i, None)
        } else if let Some((i, path)) = requested.pop_first() {
            if !emitted.insert((i, path)) {
                continue;
            }
            (i, Some(path))
        } else {
            break;
        };
        let func = &program.fns[index];
        if func.intrinsic.is_some() {
            continue;
        }
        let id = FnId(index as u32);
        let inferred = counted.as_ref().and_then(|plans| plans[index]);
        let inline = mode == Mode::Release
            && !func.clear_registers
            && (func.inline_always
                || inferred.is_some_and(|hint| hint.inline)
                || accumulators.as_ref().is_some_and(|plans| plans[index]));
        let name = route.map_or_else(|| format!("mk_fn{index}"), |r: Path| r.name(id));
        let ordinary = signature(&mut layout, func, &name, 0, route, inline, func.clear_registers)?;
        writeln!(declarations, "{ordinary};").expect("String write");
        let count = reuse.slots(index).len();
        let projected = route.is_none() && projections.body(id);
        if count == 0 && !projected {
            code.begin(&ordinary);
        } else {
            let body_name = if projected { format!("mk_project_fn{index}") } else { format!("mk_reuse_fn{index}") };
            let implementation = signature(&mut layout, func, &body_name, count, None, inline || projected, false)?;
            writeln!(declarations, "{implementation};").expect("String write");
            code.begin(&ordinary);
            let mut args: Vec<_> = func
                .params
                .iter()
                .filter(|p| p.mode != ParamMode::Ghost)
                .map(|p| format!("v{}", p.local.0))
                .collect();
            args.extend((0..count).map(|_| "&(mk_predicate_cache){0}".to_owned()));
            code.line(format!("return {body_name}({});", args.join(", ")));
            code.end();
            code.begin(&implementation);
        }
        if route.is_some() {
            code.line("(void)pending;");
        }
        // A slice loan can change its elements but never rebind its data pointer or
        // length. Give each call its own descriptor so a byte store cannot appear
        // to clobber the descriptor through C's character-type aliasing rule.
        for param in &func.params {
            let local = &func.locals[param.local.index()];
            if matches!(param.mode, ParamMode::Ref | ParamMode::RefMut)
                && matches!(local.ty.base(program), Ty::Slice(_))
            {
                let ty = layout.name(&local.ty, local.span)?;
                let id = param.local.0;
                code.line(format!("{ty} view{id} = *v{id};"));
                code.line(format!("v{id} = &view{id};"));
            }
        }
        let body = func
            .body
            .as_ref()
            .ok_or_else(|| bad_core(func.span, "missing function body"))?;
        if library.is_some() && mode == Mode::Release && route.is_none() && count == 0 && !projected {
            if let Some(ty) = checked_add::recognize(func, body) {
                checked_add::emit_c(&mut code, ty);
                code.end();
                continue;
            }
            if let Some(scale) = checked_scale::recognize(func, body) {
                scale.emit_c(&mut code);
                code.end();
                continue;
            }
            if bit_width::recognize(func, body) {
                bit_width::emit_c(&mut code);
                code.end();
                continue;
            }
        }
        // Hosted libraries have C11 memcmp. The standalone recipes have their
        // own fixed import sets, and checked builds keep the original sites.
        if library.is_some() && mode == Mode::Release
            && (!profile_02 || !crate::profile::func_02(func))
            && route.is_none() && count == 0 && !projected && lexicographic::emit(&mut code, func, body)
        {
            code.end();
            continue;
        }
        let indices = if profile_02 && crate::profile::func_02(func) {
            Default::default()
        } else {
            crate::fixed_indices::FixedIndices::analyze(program, func, body, mode, profile_02)
        };
        let tables = &table_bindings[index];
        let results = if profile_02 { Default::default() } else { crate::call_results::CallResults::analyze(func, body) };
        grouped_locals |= declare_locals(&mut code, &mut layout, func, &indices, tables, &results)?;
        if !profile_02 && crate::utf8_words::recognize(program, id) {
            needs_utf8 = true;
            let data = func.params[0].local.0;
            let at = func.params[1].local.0;
            let end = func.params[2].local.0;
            // Out-of-domain calls retain the complete original implementation,
            // including any checked fault. Empty spans need no data pointer.
            code.line(format!(
                "if (mk_utf8_vector_available && v{at} <= v{end} && v{end} <= v{data}->len)"
            ));
            code.line(format!("    return v{at} == v{end} || mk_utf8_valid(v{data}->data + v{at}, v{end} - v{at});"));
        }
        if !profile_02 && crate::crc16::recognize(program, id) {
            needs_crc16 = true;
            let data = func.params[0].local.0;
            let end = func.params[1].local.0;
            // An oversized prefix must reach the original bounds fault and its site.
            code.line(format!("if (mk_ccitt_available && v{end} <= v{data}->len) return mk_crc16_ccitt(v{data}->data, v{end});"));
        }
        if compressors[index] == Some(ShaBlock::Bytes) {
            needs_sha256 = true;
            let state = func.params[0].local.0;
            let block = func.params[1].local.0;
            code.begin("if (mk_sha256_available)");
            code.line(format!("mk_sha256_block(v{state}->data, v{block}->data);"));
            code.line("return (mk_unit){0};");
            code.end();
        }
        if compressors[index] == Some(ShaBlock::Words) {
            needs_sha256 = true;
            code.begin("if (mk_sha256_available)");
            code.line("mk_sha256_compress_words(v0->data, v1->data);");
            code.line("return (mk_unit){0};");
            code.end();
        }
        if !profile_02 && mode == Mode::Release && crate::sha256::recognize_prefix(program, id) {
            needs_sha256 = true;
            let output = layout.name(&func.ret, func.span)?;
            code.line(format!("{output} mk_prefix = {{0}};"));
            code.begin("if (mk_sha256_available && mk_sha256_try_prefix(v0->data, v1->data, v2, mk_prefix.data))");
            code.line("return mk_prefix;");
            code.end();
        }
        if let Some(range) = &checksums[index] {
            let (data, start, end) = (range.data.0, range.start.0, range.end.0);
            // The empty range never dereferences a slice. For a malformed
            // nonempty range retain the original checked fault and its site.
            code.line(format!("if (v{start} >= v{end}) return UINT64_C(0);"));
            let read = if matches!(route, Some(Path::Loan(_))) {
                "mk_consume_copy(pending, "
            } else {
                "mk_crc64_xz("
            };
            code.line(format!("if (v{end} <= v{data}->len) return {read}v{data}->data + v{start}, v{end} - v{start});"));
            if route.is_some() {
                code.line("mk_commit_copy(pending);");
            }
        }
        let fold = if profile_02 && route.is_none() && count == 0 && !projected {
            fold_stack::Plan::analyze(program, id, func, body)
        } else {
            None
        };
        if let Some(plan) = &fold {
            plan.begin(&mut code, &mut layout, func)?;
        }
        let mut emitter = Function {
            fold: fold.as_ref(),
            target,
            test_world: inputs.is_some(),
            test_process: test_process || inputs.is_some(),
            program,
            layout: &mut layout,
            func,
            mode,
            out: &mut code,
            standalone,
            decimal: &mut decimal,
            needs_checked_fault: &mut needs_checked_fault,
            needs_unroll: &mut needs_unroll,
            inferred_loop: inferred.map(|hint| hint.site),
            fixed_indices: &indices,
            call_results: &results,
            mask_uses: None,
            tables,
            in_range: Default::default(),
            kernels: &mut kernels,
            checksums: &checksums,
            compressors: &compressors,
            reuse: &reuse,
            projections: &projections,
            routes: &routes,
            requested: &mut requested,
            route,
            id,
            profile_02,
            range_guards: !profile_02 || !crate::profile::func_02(func),
            extra: &mut extra,
            loops: Vec::new(),
            owned: Vec::new(),
            library: library.is_some(),
        };
        emitter.enter(body)?;
        emitter.block(body)?;
        emitter.leave()?;
        if let Some(plan) = &fold {
            plan.finish(&mut code);
        }
        code.end();
    }
    if let Some(modules) = library {
        if has_host {
            return Err(unsupported(Span::DUMMY, "native library using a process-initialized host runtime"));
        }
        // Keep unused source helpers warning-clean under the checked -Werror toolchain.
        // The private function itself and uncalled helpers can disappear under optimization.
        code.begin("static __attribute__((unused)) void mk_library_inventory(void)");
        for (index, func) in program.fns.iter().enumerate() {
            if func.intrinsic.is_none() {
                code.line(format!("(void)&mk_fn{index};"));
            }
        }
        code.end();
        let mut interface = Layout::new(program);
        for (_, func) in public_functions(program, modules) {
            public_signature(&mut interface, func, "")?;
        }
        if interface.big {
            code.text.push_str(&crate::bigint::library_functions(&library_prefix(&program.package)));
        }
        for (index, func) in public_functions(program, modules) {
            let name = public_symbol(&program.package, &func.name);
            let declaration = public_signature(&mut layout, func, &name)?;
            let mut args = Vec::new();
            for param in &func.params {
                let id = param.local.0;
                match param.mode {
                    ParamMode::Ghost => {}
                    ParamMode::Ref => {
                        // The internal C convention predates const-qualified exports.
                        // Core loans enforce immutability of the referenced value.
                        let ty = layout.name(&func.locals[param.local.index()].ty, func.span)?;
                        args.push(format!("({ty} *)v{id}"));
                    }
                    _ => args.push(format!("v{id}")),
                }
            }
            let args = args.join(", ");
            code.begin(&format!("__attribute__((visibility(\"default\"))) {declaration}"));
            code.line(format!("return mk_fn{index}({args});"));
            code.end();
        }
    } else if runtime_main {
        let (entry_id, main) = entry_point(program)?;
        if !cases.is_empty() {
            code.line("static size_t mk_selected_case;");
        }
        // The entry runs as the root task (or directly, without `thread`) and returns
        // its exit status through the runtime.
        code.begin("static void mk_entry(void *ret)");
        for (index, f) in program.fns.iter().enumerate() {
            if f.intrinsic.is_none() {
                code.line(format!("(void)&mk_fn{index};"));
            }
        }
        if !cases.is_empty() {
            code.begin("switch (mk_selected_case)");
            for (index, id) in cases.iter().enumerate() {
                code.line(format!("case {index}: (void)mk_fn{}(); break;", id.0));
            }
            code.line("default: break;");
            code.end();
            code.line("*(uint8_t *)ret = 0;");
        } else if main.ret == Ty::Unit {
            code.line(format!("(void)mk_fn{}();", entry_id.0));
            code.line("*(uint8_t *)ret = 0;");
        } else {
            code.line(format!("*(uint8_t *)ret = mk_fn{}();", entry_id.0));
        }
        code.end();
        code.begin(MAIN_WITH_ARGS);
        if !cases.is_empty() {
            // The native test launcher starts with an empty environment
            // except for sanitizer configuration. The sanitizer has read
            // those options before main. Restore the interpreter's empty
            // world before starting any worker or executing user code.
            // Supplied worlds read only their own table. Linux and Windows
            // recipes reject sanitizers and need no unsetenv import.
            let reads_process_env = !test_process && inputs.is_none() && (captures_env || host_ops.contains(&HostOp::EnvGet));
            if reads_process_env && !cfg!(any(target_os = "linux", windows)) {
                code.line("extern int unsetenv(const char *);");
                code.line("if (unsetenv(\"ASAN_OPTIONS\") || unsetenv(\"TSAN_OPTIONS\")) return 2;");
            }
            code.line("if (argc != 2 || !argv[1][0]) return 2;");
            code.line("size_t selected = 0;");
            code.begin("for (const char *p = argv[1]; *p; ++p)");
            code.line("if (*p < '0' || *p > '9') return 2;");
            code.line("size_t digit = (size_t)(*p - '0');");
            code.line("if (selected > (SIZE_MAX - digit) / 10) return 2;");
            code.line("selected = selected * 10 + digit;");
            code.end();
            code.line(format!("if (selected >= {}) return 2;", cases.len()));
            code.line("mk_selected_case = selected;");
        }
        // The manifest is part of the artifact even if a granted thread
        // capability goes unused. Only the threaded entry creates workers.
        let start = if threads { "mk_rt_main" } else { "mk_rt_main_single" };
        let (workers, stack) = (runtime.workers, runtime.task_stack_kib);
        code.line("uint8_t status = 0;");
        code.line(format!("mk_rt_set_max_handles(UINT32_C({}));", runtime.max_handles));
        code.line(format!("{start}(argc, argv, mk_entry, &status, UINT32_C({workers}), UINT32_C({stack}));"));
        code.line("return (int)status;");
        code.end();
    } else {
        let entry = program
            .entry
            .and_then(|id| program.fns.get(id.index()).map(|f| (id, f)))
            .ok_or_else(|| {
                bad_core(
                    Span::DUMMY,
                    "library packages are not supported in 0.1: missing main::main",
                )
            })?;
        let (entry_id, main) = entry;
        if main.name != QName::new("main", "main")
            || !main.params.is_empty()
            || !main.requires.is_empty()
            || main.intrinsic.is_some()
            || !matches!(main.ret, Ty::Unit | Ty::Int(IntTy::U8))
        {
            return Err(bad_core(
                main.span,
                "expected a parameterless main::main returning () or u8 with no precondition",
            ));
        }
        code.begin(if code.reads_owned_stdin {
            "static int mk_run_with_stdin(void)"
        } else if cases.is_empty() && !has_host {
            "int main(void)"
        } else {
            MAIN_WITH_ARGS
        });
        if has_host { code.line("mk_os_init(argc, argv);"); }
        for (index, f) in program.fns.iter().enumerate() {
            if f.intrinsic.is_none() {
                // Uncalled functions, including #[test] functions, still have internal linkage.
                code.line(format!("(void)&mk_fn{index};"));
            }
        }
        if !cases.is_empty() {
            // The checked runtime has a fixed import inventory. Parse the harness
            // index locally and reject malformed or overflowing selections.
            code.line("if (argc != 2 || !argv[1][0]) return 2;");
            code.line("size_t selected = 0;");
            code.begin("for (const char *p = argv[1]; *p; ++p)");
            code.line("if (*p < '0' || *p > '9') return 2;");
            code.line("size_t digit = (size_t)(*p - '0');");
            code.line("if (selected > (SIZE_MAX - digit) / 10) return 2;");
            code.line("selected = selected * 10 + digit;");
            code.end();
            code.begin("switch (selected)");
            for (index, id) in cases.iter().enumerate() {
                code.line(format!("case {index}: (void)mk_fn{}(); return 0;", id.0));
            }
            code.line("default: return 2;");
            code.end();
        } else if main.ret == Ty::Unit {
            code.line(format!("(void)mk_fn{}();", entry_id.0));
            code.line("return 0;");
        } else {
            code.line(format!("return (int)mk_fn{}();", entry_id.0));
        }
        code.end();
        if code.reads_owned_stdin {
            code.begin("int main(void)");
            code.line("MK_STDIN_LOCK();");
            code.line("int status = mk_run_with_stdin();");
            code.line("MK_STDIN_UNLOCK();");
            code.line("return status;");
            code.end();
        }
    }
    let mut algorithms = String::new();
    if needs_utf8 {
        algorithms.push_str(include_str!("utf8.c"));
        algorithms.push('\n');
    }
    if checksums.iter().any(Option::is_some) {
        algorithms.push_str(include_str!("crc64.c"));
        if !emitted.is_empty() {
            algorithms.push_str(include_str!("copy_crc.c"));
        }
    }
    if needs_crc16 {
        algorithms.push_str(include_str!("crc16.c"));
    }
    if needs_sha256 {
        algorithms.push_str(include_str!("sha256.c"));
        if code.text.contains("mk_sha256_pair_bytes(") {
            algorithms.push_str(include_str!("sha256/byte_pair.c"));
        }
    }
    if ["mk_order_bytes(", "mk_same_bytes(", "mk_shared_bytes("].iter().any(|name| code.text.contains(name)) {
        algorithms.push_str(stream_prefix::PRELUDE);
    }
    if needs_unroll {
        algorithms.push_str(include_str!("unroll.h"));
    }
    if code.text.contains("mk_i_mul_fails(") {
        algorithms.push_str(integer::PRODUCT_PRELUDE);
    }
    if code.text.contains("mk_i_signed_sum_fails(") {
        algorithms.push_str(integer::SUM_PRELUDE);
    }
    if code.reads_owned_stdin {
        algorithms.push_str(OWNED_STDIN);
    }
    if grouped_locals {
        algorithms.push_str(LOCAL_DECLARATIONS);
    }
    // [0.2] Fixed preludes with identifiers outside the restricted subset, in this order.
    let (glue_prototypes, glue_definitions) = std::mem::take(&mut extra.glue).finish(&mut layout)?;
    if layout.wide {
        algorithms.push_str(crate::int128::PRELUDE);
    }
    if layout.big {
        // Tasks share magnitudes, and a library cannot tell whether its callers do.
        if threads || library.is_some() {
            algorithms.push_str(crate::bigint::SHARED);
        }
        algorithms.push_str(crate::bigint::PRELUDE);
    }
    if layout.atomics || inputs.is_some() || test_process {
        algorithms.push_str(crate::tasks::ATOMIC_PRELUDE);
    }
    if program.fns.iter().any(|f| f.clear_registers && f.body.is_some()) {
        algorithms.push_str(CLEAR_REGISTERS_GUARD);
    }
    if needs_checked_fault {
        declarations.push_str(CHECKED_FAULT);
    }
    declarations.insert_str(0, &table_pool.declarations(&mut layout)?);
    let mut runtime_declarations = String::new();
    if runtime_main || extra.tasks {
        runtime_declarations.push_str(crate::tasks::RUNTIME_DECLARATIONS);
    }
    if extra.locks {
        runtime_declarations.push_str(crate::tasks::LOCK_DECLARATIONS);
    }
    let mut support = glue_prototypes;
    support.push_str(&glue_definitions);
    for thunk in extra.thunks.values() {
        support.push_str(thunk);
    }
    if extra.heap || !support.is_empty() {
        let source = if library.is_some() {
            crate::tasks::HeapSource::Library
        } else if runtime_main {
            crate::tasks::HeapSource::Runtime
        } else {
            crate::tasks::HeapSource::Process
        };
        let calls = format!("{support}{}", code.text);
        runtime_declarations.push_str(&crate::tasks::heap_declarations(source, extra.grow, &calls));
    }
    if extra.intrinsic_fault {
        runtime_declarations.push_str(crate::tasks::INTRINSIC_FAULT);
    }
    runtime_declarations.push_str(&extra.integers.definitions);
    for constant in extra.consts.values() {
        runtime_declarations.push_str(constant);
    }
    declarations.insert_str(0, &runtime_declarations);
    let (kernel_prelude, mut integer_prelude, decimal_prelude) =
        (kernels.prelude(), integer::prelude(&code.text), decimal.prelude());
    // [0.2] Empty for every unit without a 128-bit operation.
    integer_prelude.push_str(&crate::int128::helpers(&code.text));
    let mut sections = vec![
        HEADER,
        &algorithms,
        &kernel_prelude,
        &layout.definitions,
        &declarations,
        &integer_prelude,
        &layout.helpers,
        &decimal_prelude,
    ];
    // A 0.1 unit has no section here, so its bytes are unchanged.
    if !support.is_empty() {
        sections.push(&support);
    }
    sections.push(&code.text);
    Ok(sections.join("\n"))
}

/// The declaration of a host operation with the parameter types of `rt_abi.h`.
pub(crate) fn host_declaration(op: HostOp) -> String {
    use HostParam::*;
    let args = op
        .params()
        .iter()
        .map(|p| match p {
            Byte => "uint8_t",
            Port => "uint16_t",
            U32 => "uint32_t",
            Word => "uint64_t",
            Handle => "int64_t",
            Bytes => "const uint8_t *, uint64_t",
            Buffer => "uint8_t *, uint64_t",
            U64 => "uint64_t",
        })
        .collect::<Vec<_>>()
        .join(", ");
    format!("extern int64_t mk_{}({args});", op.name())
}

fn entry_point(program: &Program) -> GenResult<(FnId, &Func)> {
    let (entry_id, main) = program
        .entry
        .and_then(|id| program.fns.get(id.index()).map(|f| (id, f)))
        .ok_or_else(|| bad_core(Span::DUMMY, "missing main::main"))?;
    if main.name != QName::new("main", "main")
        || !main.params.is_empty()
        || !main.requires.is_empty()
        || main.intrinsic.is_some()
        || !matches!(main.ret, Ty::Unit | Ty::Int(IntTy::U8))
    {
        return Err(bad_core(
            main.span,
            "expected a parameterless main::main returning () or u8 with no precondition",
        ));
    }
    Ok((entry_id, main))
}


fn public_functions<'a>(
    program: &'a Program,
    modules: &'a BTreeSet<String>,
) -> impl Iterator<Item = (usize, &'a Func)> {
    program.fns.iter().enumerate().filter(move |(_, f)| {
        f.public && !f.test && f.intrinsic.is_none() && modules.contains(&f.name.module)
    })
}

/// [0.2] C0722: what `emit-c --library` cannot export (`kotowari/05-toolchain.md` §11.3,
/// §11.9). Every 0.1 public function passes.
fn refuse_export(program: &Program, func: &Func) -> GenResult<()> {
    let owns = |ty: &Ty| {
        crate::drop_glue::owns_container(program, ty)
            || matches!(ty.base(program), Ty::Mutex(_) | Ty::Atomic(_) | Ty::Task(_))
    };
    // Drop glue stops at a slice because its owner releases the elements. A foreign caller
    // would still have to build them.
    let runtime_typed = |ty: &Ty| owns(ty) || matches!(ty.base(program), Ty::Slice(t) if owns(t));
    let reason = if func.name.name.contains('<') {
        "a generic function instance"
    } else if func.partial {
        "a partial function"
    } else if func.effects.iter().any(|e| !matches!(e, Effect::Io | Effect::Alloc)) {
        "a function with an effect other than `io` and `alloc`"
    } else if func
        .params
        .iter()
        .any(|p| p.mode != ParamMode::Ghost && runtime_typed(&func.locals[p.local.index()].ty))
        || runtime_typed(&func.ret)
    {
        "a function whose parameters or result own heap or runtime storage"
    } else {
        return Ok(());
    };
    Err(makoto_base::Diagnostic::error(
        crate::C_REFUSED_EXPORT,
        func.span,
        format!("`{}::{}` is {reason}, which a native library cannot export", func.name.module, func.name.name),
    ))
}

// Package names can include '-' while C identifiers cannot. Preserve ordinary names
// and use a separate, fully encoded namespace for every other byte string.
fn package_component(package: &str) -> String {
    if package.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_') {
        return format!("{}{package}", package.len());
    }
    let mut encoded = format!("x{}_", package.len());
    for byte in package.bytes() {
        write!(encoded, "{byte:02x}").expect("String write");
    }
    encoded
}

/// Link name of a function exported from a generated C library. A method is
/// `<type>::<method>` in Core. Its type is written like the module, with the length of each
/// part first. No function name begins with a digit, so the two kinds differ.
pub fn public_symbol(package: &str, name: &QName) -> String {
    let mut symbol = format!("makoto_{}_{}{}_", package_component(package), name.module.len(), name.module);
    let (path, own) = name.name.rsplit_once("::").unwrap_or(("", &name.name));
    for part in path.split("::").filter(|part| !part.is_empty()) {
        write!(symbol, "{}{part}", part.len()).expect("String write");
    }
    if !path.is_empty() {
        symbol.push('_');
    }
    symbol + own
}

/// Declare each Core slot independently. Large functions avoid a separate
/// address-taking statement for every local, including destinations that are
/// assigned but never read. All executable initializers remain at their sites.
fn declare_locals(
    code: &mut Code, layout: &mut Layout<'_>, func: &Func, indices: &crate::fixed_indices::FixedIndices,
    tables: &crate::constant_tables::Bindings, results: &crate::call_results::CallResults,
) -> GenResult<bool> {
    let (params, locals) = func.locals.split_at(func.params.len());
    for (i, _) in params.iter().enumerate().filter(|(_, p)| !p.ghost) {
        code.line(format!("(void)&v{i};"));
    }
    // One short function is cheaper to spell without a prelude. Bound each
    // declaration line for readability and C implementations' line limits.
    let slots = locals.iter().enumerate().filter(|(i, local)| {
        let id = LocalId((params.len() + i) as u32);
        !local.ghost && indices.get(id).is_none() && !tables.contains(id) && results.target(id).is_none()
    });
    let grouped = slots.clone().take(8).count() == 8;
    // A managed slot starts as zero, which owns nothing.
    let mut by_type = BTreeMap::<(String, bool), Vec<usize>>::new();
    for (i, local) in slots {
        if matches!(local.ty.base(layout.program()), Ty::Slice(_)) {
            return Err(unsupported(local.span, "local slice bindings"));
        }
        let id = params.len() + i;
        let ty = layout.name(&local.ty, local.span)?;
        let managed = crate::bigint::managed(layout.program(), &local.ty);
        // Current local layouts have complete typedef names. If a future
        // layout spells a pointer or other declarator inline, keep it separate
        // so a declarator such as `T *a, b` cannot change the type of b.
        if grouped && ty.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
            by_type.entry((ty, managed)).or_default().push(id);
        } else if managed {
            code.line(format!("{ty} v{id} = {{0}};"));
            code.line(format!("(void)&v{id};"));
        } else {
            code.line(format!("{ty} v{id};"));
            code.line(format!("(void)&v{id};"));
        }
    }
    let emitted_groups = !by_type.is_empty();
    for ((ty, managed), ids) in by_type {
        let zero = if managed { " = {0}" } else { "" };
        for chunk in ids.chunks(16) {
            let mut line = format!("MK_UNUSED_LOCAL {ty} v{}{zero}", chunk[0]);
            for id in &chunk[1..] {
                write!(line, ", v{id}{zero}").expect("String write");
            }
            line.push(';');
            code.line(line);
        }
    }
    Ok(emitted_groups)
}

fn public_signature(layout: &mut Layout<'_>, func: &Func, name: &str) -> GenResult<String> {
    if matches!(func.ret, Ty::Slice(_)) {
        return Err(unsupported(func.span, "returning a slice"));
    }
    let result = layout.name(&func.ret, func.span)?;
    let mut params = parameters(layout, func, true)?;
    if params.is_empty() {
        params.push("void".into());
    }
    Ok(format!("{result} {name}({})", params.join(", ")))
}

fn library_prefix(package: &str) -> String {
    format!("makoto_{}_", package_component(package))
}

/// Give generated C declarations and fixtures the type names used by the
/// package's public header. The generator reserves the leading `mk_` prefix
/// for type names in these fragments. Nested names keep their inner prefixes.
pub fn qualify_library_types(package: &str, source: &str) -> String {
    let prefix = library_prefix(package);
    source.split_inclusive(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .map(|token| token.strip_prefix("mk_").map_or_else(|| token.to_owned(), |ty| format!("{prefix}{ty}")))
        .collect()
}

#[cfg(test)]
#[test]
fn qualifies_only_the_outer_type_prefix_for_a_dashed_package() {
    assert_eq!(
        crate::qualify_library_types("a-b", "mk_opt_mk_a2_mk_s0 get_mk_s0(const mk_s0 *s);\n"),
        "makoto_x3_612d62_opt_mk_a2_mk_s0 get_mk_s0(const makoto_x3_612d62_s0 *s);\n"
    );
}

pub(crate) fn library_header(program: &Program, modules: &BTreeSet<String>) -> GenResult<String> {
    let mut layout = Layout::new(program);
    let mut declarations = String::new();
    for (_, func) in public_functions(program, modules) {
        refuse_export(program, func)?;
        let signature = public_signature(&mut layout, func, &public_symbol(&program.package, &func.name))?;
        writeln!(declarations, "{signature};").expect("String write");
    }
    if layout.big {
        layout.definitions.insert_str(0, crate::bigint::LIBRARY_HEADER);
    }
    // Each library has a separate type table. Qualify its type names so headers from
    // different packages can be consumed together even when both contain e.g. mk_s0.
    let guard = format!("MAKOTO_HEADER_{}", package_component(&program.package));
    Ok(format!("#ifndef {guard}\n#define {guard}\n{HEADER}{}{}#endif\n",
        qualify_library_types(&program.package, &layout.definitions),
        qualify_library_types(&program.package, &declarations)))
}

fn parameters(layout: &mut Layout<'_>, func: &Func, public: bool) -> GenResult<Vec<String>> {
    let mut params = Vec::new();
    for param in &func.params {
        if param.mode == ParamMode::Ghost {
            continue;
        }
        let local = func
            .locals
            .get(param.local.index())
            .ok_or_else(|| bad_core(func.span, "unknown parameter local"))?;
        if matches!(local.ty.base(layout.program()), Ty::Slice(_)) && param.mode == ParamMode::Value {
            return Err(unsupported(local.span, "slices passed by value"));
        }
        let name = layout.name(&local.ty, local.span)?;
        let pointer = if matches!(param.mode, ParamMode::Ref | ParamMode::RefMut) {
            "*"
        } else {
            ""
        };
        let qualifier = if public && param.mode == ParamMode::Ref { "const " } else { "" };
        // [0.2] An exclusive loan is the only access path to its referent for the call
        // (the loan rules of ch. 03 §6.2). Slice descriptors are copied on entry instead.
        let pointer = if !public
            && layout.restrict
            && param.mode == ParamMode::RefMut
            && !matches!(local.ty.base(layout.program()), Ty::Slice(_))
        {
            "*restrict "
        } else {
            pointer
        };
        params.push(format!("{qualifier}{name} {pointer}v{}", param.local.0));
    }
    Ok(params)
}

fn signature(
    layout: &mut Layout<'_>,
    func: &Func,
    name: &str,
    caches: usize,
    route: Option<Path>,
    inline: bool,
    clear_registers: bool,
) -> GenResult<String> {
    if matches!(func.ret, Ty::Slice(_)) {
        return Err(unsupported(func.span, "returning a slice"));
    }
    let result = layout.name(&func.ret, func.span)?;
    let mut params = parameters(layout, func, false)?;
    params.extend((0..caches).map(|i| format!("mk_predicate_cache *cache{i}")));
    if route.is_some() {
        params.push("mk_pending_copy *pending".to_owned());
    }
    let params = if params.is_empty() {
        "void".to_owned()
    } else {
        params.join(", ")
    };
    let storage = if clear_registers {
        CLEAR_REGISTERS
    } else if inline {
        INLINE_ALWAYS
    } else {
        "static "
    };
    Ok(format!("{storage}{result} {name}({params})"))
}

// Fixed-width octal escapes encode every byte, including NUL, independently of the
// compiler execution character set, preprocessing trigraphs and adjacent digits.
fn c_bytes(bytes: &[u8]) -> String {
    let mut text = String::with_capacity(4 * bytes.len() + 2);
    text.push('"');
    for &byte in bytes {
        text.push('\\');
        text.push(char::from(b'0' + (byte >> 6)));
        text.push(char::from(b'0' + ((byte >> 3) & 7)));
        text.push(char::from(b'0' + (byte & 7)));
    }
    text.push('"');
    text
}

struct Function<'p, 'e> {
    fold: Option<&'e fold_stack::Plan>,
    target: crate::target::Target,
    test_world: bool,
    test_process: bool,
    program: &'p Program,
    layout: &'e mut Layout<'p>,
    func: &'p Func,
    mode: Mode,
    out: &'e mut Code,
    standalone: bool,
    decimal: &'e mut DecimalOutput,
    needs_checked_fault: &'e mut bool,
    needs_unroll: &'e mut bool,
    inferred_loop: Option<Site>,
    fixed_indices: &'e crate::fixed_indices::FixedIndices,
    call_results: &'e crate::call_results::CallResults,
    mask_uses: Option<Vec<u8>>,
    tables: &'e crate::constant_tables::Bindings,
    in_range: std::collections::BTreeSet<Site>,
    kernels: &'e mut crate::parallel_loops::Kernels,
    checksums: &'e [Option<crate::crc_loop::CrcRange>],
    compressors: &'e [Option<ShaBlock>],
    reuse: &'e crate::predicate_reuse::Reuse,
    projections: &'e crate::projected_calls::Plan,
    routes: &'e Routes,
    requested: &'e mut BTreeSet<(usize, Path)>,
    route: Option<Path>,
    id: FnId,
    /// [0.2] The program uses a 0.2 construct.
    profile_02: bool,
    /// The function has only 0.1 shapes, even when called by a 0.2 program.
    range_guards: bool,
    extra: &'e mut emit_02::Extra,
    loops: Vec<emit_02::LoopFrame>,
    /// The slots of managed types that this function releases at its exit.
    owned: Vec<LocalId>,
    library: bool,
}

impl Function<'_, '_> {
    fn slot(&self, id: LocalId, span: Span) -> GenResult<(&Ty, String)> {
        let slot = self
            .func
            .locals
            .get(id.index())
            .filter(|l| !l.ghost)
            .ok_or_else(|| bad_core(span, "unknown or erased executable local"))?;
        let indirect = self
            .func
            .params
            .iter()
            .any(|p| p.local == id && matches!(p.mode, ParamMode::Ref | ParamMode::RefMut));
        let name = if let Some(table) = self.tables.name(id) {
            table
        } else if indirect {
            format!("(*v{})", id.0)
        } else {
            format!("v{}", id.0)
        };
        Ok((&slot.ty, name))
    }

    fn operand(&mut self, operand: &Operand, span: Span) -> GenResult<(Ty, String)> {
        match operand {
            Operand::Copy(id) | Operand::Move(id) => {
                self.slot(*id, span).map(|(t, s)| (t.clone(), s))
            }
            Operand::Const(ConstVal::Bool(b)) => Ok((Ty::Bool, u8::from(*b).to_string())),
            Operand::Const(ConstVal::Unit) => Ok((Ty::Unit, "(mk_unit){0}".to_owned())),
            Operand::Const(ConstVal::BigInt { value, unsigned }) => {
                self.layout.big = true;
                Ok((Ty::big(*unsigned), self.extra.integers.value(value, span)?))
            }
            Operand::Const(ConstVal::Int { ty, value }) => {
                // A literal can need the wide carrier without a wide local.
                self.layout.wide |= ty.is_wide();
                integer::literal(*ty, value)
                    .map(|text| (Ty::Int(*ty), text))
                    .ok_or_else(|| bad_core(span, "invalid integer constant"))
            }
            Operand::Const(ConstVal::Bytes(_)) => {
                Err(bad_core(span, "byte literal outside print_str"))
            }
        }
    }

    fn place(&mut self, place: &Place, span: Span) -> GenResult<(Ty, String)> {
        let (root_ty, mut expr) = self.slot(place.local, span)?;
        let mut ty = root_ty.clone();
        if self.profile_02 {
            let mut projections = place.proj.iter();
            while let Some(proj) = projections.next() {
                (ty, expr) = self.project_02(proj, &mut projections, ty, expr, span)?;
            }
            return Ok((ty, expr));
        }
        for proj in &place.proj {
            match (proj, &ty) {
                (Proj::Field(i), Ty::Struct(id)) => {
                    let Some(TypeDef::Struct(s)) = self.program.types.get(id.index()) else {
                        return Err(bad_core(span, "field of unknown struct"));
                    };
                    ty = s
                        .fields
                        .get(*i as usize)
                        .ok_or_else(|| bad_core(span, "unknown field"))?
                        .ty
                        .clone();
                    expr.push_str(&format!(".f{i}"));
                }
                (Proj::Index(_), Ty::Array(elem, 0)) => {
                    // There is no object of element type inside a one-byte empty array.
                    // This expression is reachable only outside the domain of a release.
                    expr = format!("({}){{0}}", self.layout.name(elem, span)?);
                    ty = *elem.clone();
                }
                (Proj::Index(i), Ty::Array(elem, _) | Ty::Slice(elem)) => {
                    let subscript = if let Some(n) = self.fixed_indices.get(*i) {
                        n.to_string()
                    } else {
                        self.slot(*i, span)?.1
                    };
                    expr.push_str(&format!(".data[{subscript}]"));
                    ty = *elem.clone();
                }
                (Proj::Deref | Proj::Variant(_) | Proj::Range(..), _) => {
                    return Err(unsupported(span, "`Deref`, `Variant` and `Range` projections"))
                }
                _ => return Err(bad_core(span, "invalid place projection")),
            }
        }
        Ok((ty, expr))
    }

    fn length(&mut self, place: &Place, span: Span) -> GenResult<(String, Option<u32>)> {
        if self.profile_02 {
            let (ty, expr) = self.place(place, span)?;
            return match ty.base(self.program) {
                Ty::Array(_, n) => Ok((format!("UINT64_C({n})"), Some(*n))),
                Ty::Slice(_) | Ty::Vec(_) => Ok((format!("({expr}).len"), None)),
                _ => Err(bad_core(span, "expected array, slice or vector place")),
            };
        }
        let (ty, expr) = self.place(place, span)?;
        match ty {
            Ty::Array(_, n) => Ok((format!("UINT64_C({n})"), Some(n))),
            Ty::Slice(_) => Ok((format!("{expr}.len"), None)),
            _ => Err(bad_core(span, "expected array or slice place")),
        }
    }

    fn block(&mut self, block: &[Stmt]) -> GenResult<()> {
        // Each block has a fresh table. Observe barriers before a multi-statement
        // fusion can consume them. The original Core and all earlier bindings
        // stay intact, including any intermediates live after this block.
        let mut masks = boolean::Window::default();
        let mut remaining = block;
        while let Some((stmt, rest)) = remaining.split_first() {
            if self.mode == Mode::Release && self.route.is_none() && masks.emit(self, stmt)? {
                remaining = rest;
                continue;
            }
            if self.route.is_none() && self.reuse.slots(self.id.index()).is_empty() {
                if let Some(group) =
                    self.routes
                        .group(self.program, self.func, self.reuse, remaining)
                {
                    self.out.begin("");
                    self.out.line("mk_pending_copy pair = {0};");
                    let (calls, after) = remaining.split_at(group.len());
                    for (s, route) in calls.iter().zip(group) {
                        let StmtKind::Call {
                            dst,
                            callee: Callee::Fn(id),
                            args,
                            ..
                        } = &s.kind
                        else {
                            return Err(bad_core(s.span, "expected a copy or checksum call"));
                        };
                        self.call(
                            *dst,
                            *id,
                            args,
                            s.site,
                            s.span,
                            Some((Path::Loan(route), "&pair")),
                        )?;
                    }
                    self.out.line("mk_commit_copy(&pair);");
                    self.out.end();
                    remaining = after;
                    continue;
                }
            }
            if let Some((next, after)) = rest.split_first() {
                if self.route.is_none()
                    && !self.profile_02
                    && (self.fuse_console_output(stmt, next)?
                        || self.fuse_copy_crc(stmt, next)?
                        || self.fuse_sha_pair(stmt, next)?)
                {
                    remaining = after;
                    continue;
                }
            }
            self.statement(stmt)?;
            // A checksum normally consumes the suffix. An empty range, or a
            // checksum on a different input, can leave it live. Drain those
            // cases before running the rest of this block without barriers.
            if !rest.is_empty()
                && matches!(self.route, Some(Path::Loan(Route { src: None, .. })))
                && matches!(&stmt.kind, StmtKind::Call { callee: Callee::Fn(id), .. }
                    if self.checksums[id.index()].is_some())
            {
                self.out.line("mk_commit_copy(pending);");
                let saved = self.route.take();
                let result = self.block(rest);
                self.route = saved;
                return result;
            }
            remaining = rest;
        }
        Ok(())
    }

    fn fuse_sha_pair(&mut self, first: &Stmt, second: &Stmt) -> GenResult<bool> {
        let Some((kind, args)) = crate::sha256::adjacent_pair(self.compressors, first, second) else {
            return Ok(false);
        };
        // Distinct owned roots have separate storage. Only borrowed roots can
        // alias each other at a foreign C entry.
        let borrowed = |local| self.func.params.iter().any(|p| {
            p.local == local && matches!(p.mode, ParamMode::Ref | ParamMode::RefMut)
        });
        let may_alias = borrowed(args[0]) && (borrowed(args[2]) || borrowed(args[3]));
        let mut fields = Vec::with_capacity(5);
        for local in args {
            fields.push(format!("{}.data", self.slot(local, first.span)?.1));
        }
        fields.push(u8::from(may_alias).to_string());
        let helper = match kind {
            ShaBlock::Bytes => "mk_sha256_pair_bytes",
            ShaBlock::Words => "mk_sha256_pair_words",
        };
        self.out.begin(&format!("if (!(mk_sha256_available && {helper}({})))", fields.join(", ")));
        self.statement(first)?;
        self.statement(second)?;
        self.out.end();
        Ok(true)
    }

    /// Coalesce adjacent output calls. A flush ends the pair and is emitted
    /// immediately, before any subsequent input, checked operation or call.
    fn fuse_console_output(&mut self, first: &Stmt, second: &Stmt) -> GenResult<bool> {
        let StmtKind::Call { dst: None, callee: Callee::Fn(id), args, .. } = &first.kind else {
            return Ok(false);
        };
        let Some(op @ (Intrinsic::PrintInt | Intrinsic::PrintUint | Intrinsic::PrintBool | Intrinsic::PrintStr)) =
            self.program.fns[id.index()].intrinsic else { return Ok(false) };
        let StmtKind::Call { dst: None, callee: Callee::Fn(next), args: tail, .. } = &second.kind else {
            return Ok(false);
        };
        let (suffix, flush) = match (self.program.fns[next.index()].intrinsic, tail.as_slice()) {
            (Some(Intrinsic::Println), []) => (&b"\n"[..], true),
            (Some(Intrinsic::PrintStr), [Arg::Value(Operand::Const(ConstVal::Bytes(bytes)))]) => (bytes.as_slice(), false),
            _ => return Ok(false),
        };
        let [Arg::Value(value)] = args.as_slice() else { return Ok(false) };
        match (op, value) {
            (Intrinsic::PrintInt | Intrinsic::PrintUint, _) => {
                let [byte] = suffix else { return Ok(false) };
                self.write_decimal(value, first.span, op == Intrinsic::PrintInt, Some(*byte))?;
            }
            // Both boolean spellings contain the suffix. Bound the duplicated literal data.
            (Intrinsic::PrintBool, _) if suffix.len() <= 32 => self.write_bool(value, first.span, suffix)?,
            // Keep the joined literal within the C11 minimum translation limit.
            (Intrinsic::PrintStr, Operand::Const(ConstVal::Bytes(text))) if text.len().saturating_add(suffix.len()) <= 4095 => {
                let joined = [text.as_slice(), suffix].concat();
                self.out.line(format!("(void)fwrite({}, 1, {}, stdout);", c_bytes(&joined), joined.len()));
            }
            _ => return Ok(false),
        }
        if flush {
            self.out.line("(void)fflush(stdout);");
        }
        Ok(true)
    }

    fn fuse_copy_crc(&mut self, traversal: &Stmt, call: &Stmt) -> GenResult<bool> {
        let StmtKind::While {
            head, cond, body, ..
        } = &traversal.kind
        else {
            return Ok(false);
        };
        let StmtKind::Call {
            dst: Some(dst),
            callee: Callee::Fn(id),
            args,
            ..
        } = &call.kind
        else {
            return Ok(false);
        };
        let Some(range) = &self.checksums[id.index()] else {
            return Ok(false);
        };
        let Arg::Shared(data) = &args[range.data.index()] else {
            return Ok(false);
        };
        // Call operands compared at loop entry must also be unchanged at exit.
        let bound = |p: LocalId| match &args[p.index()] {
            Arg::Value(o @ Operand::Const(_)) => Some(o),
            Arg::Value(o @ Operand::Copy(local))
                if self
                    .func
                    .params
                    .iter()
                    .any(|p| p.local == *local && p.mode == ParamMode::Value) =>
            {
                Some(o)
            }
            _ => None,
        };
        let (Some(start), Some(end)) = (bound(range.start), bound(range.end)) else {
            return Ok(false);
        };
        if !data.proj.is_empty() {
            return Ok(false);
        }
        let Some(plan) =
            crate::parallel_loops::LoopPlan::analyze(self.func, head, cond, body, self.mode, Some(self.tables))
        else {
            return Ok(false);
        };
        let start = self.operand(start, call.span)?.1;
        let end = self.operand(end, call.span)?.1;
        let result = self.call_results.target(*dst).unwrap_or(*dst);
        let Some((guard, advance)) = plan.checksum_copy(data.local, &start, &end, result) else {
            return Ok(false);
        };

        self.out.begin(&format!("if ({guard})"));
        self.out.line(advance);
        // The head still initializes its final condition and optional length.
        self.block(head)?;
        self.out.end();
        self.out.begin("else");
        self.statement(traversal)?;
        self.statement(call)?;
        self.out.end();
        Ok(true)
    }

    fn statement(&mut self, stmt: &Stmt) -> GenResult<()> {
        let span = stmt.span;
        if let Some(Path::Loan(route)) = self.route {
            match &stmt.kind {
                // The tracked output is always a byte slice. Length and bounds
                // checks only inspect the descriptor, never its elements.
                StmtKind::Let {
                    rv: Rvalue::Load(place),
                    ..
                }
                | StmtKind::Assign { place, .. }
                    if place.local == route.dst =>
                {
                    if matches!(place.proj.as_slice(), [Proj::Index(_)]) {
                        let (_, byte) = self.place(place, span)?;
                        self.out
                            .line(format!("mk_observe_byte(pending, &({byte}));"));
                    } else {
                        self.out.line("mk_commit_copy(pending);");
                    }
                }
                StmtKind::While {
                    head, cond, body, unroll, ..
                } => {
                    let unroll = *unroll || self.inferred_loop == Some(stmt.site);
                    let plan = crate::parallel_loops::LoopPlan::analyze(
                        self.func, head, cond, body, self.mode, Some(self.tables),
                    );
                    if let Some(shift) =
                        plan.as_ref().and_then(|plan| plan.shift_pending(route.dst))
                    {
                        self.out.line(shift);
                    } else if route.src.is_none() {
                        // Arbitrary loop bodies may access the pending region or fault.
                        // Instrument ordinary accesses and bypass unchecked bulk readers.
                        return self.emit_loop(head, cond, body, span, unroll);
                    } else {
                        self.out.line("mk_commit_copy(pending);");
                        if let Some(plan) = plan.filter(|plan| {
                            plan.byte_copy().is_some_and(|(dst, src)| {
                                dst == route.dst && Some(src) == route.src
                            })
                        }) {
                            self.out.line(plan.hold_copy());
                        }
                    }
                    // A successful hold or shift advances the loop to its limit.
                    // A miss has committed the write before the original traversal.
                    self.route = None;
                    let result = self.statement(stmt);
                    self.route = Some(Path::Loan(route));
                    return result;
                }
                _ => {}
            }
        }
        match &stmt.kind {
            StmtKind::Let { dst, rv } => self.initialize(*dst, rv, stmt)?,
            StmtKind::Assign { place, src } => {
                let (ty, target) = self.place(place, span)?;
                let (_, value) = self.operand(src, span)?;
                if target != value {
                    self.own(src, span)?;
                    self.vacate(&ty, &target, span)?;
                    self.out.line(format!("{target} = {value};"));
                }
            }
            StmtKind::BoundsCheck { dst, index, place } => {
                if self.fixed_indices.get(*dst).is_some() {
                    return Ok(());
                }
                let (_, dst) = self.slot(*dst, span)?;
                let (_, index) = self.operand(index, span)?;
                let (len, fixed) = self.length(place, span)?;
                let saved = if self.in_range.contains(&stmt.site) || self.fixed_indices.bounded(stmt.site) {
                    index
                } else if self.mode == Mode::Checked {
                    self.fault(stmt, "bounds", Some(format!("{index} >= {len}")))?;
                    index
                } else {
                    // A defined C subscript even for an unproved input. This arithmetic
                    // belongs to the binding, never to a later Load or Assign.
                    match fixed {
                        Some(0) => "0".to_owned(),
                        Some(_) => format!("({index}) % {len}"),
                        None => format!(
                            "(({index}) < {len} ? ({index}) : ({index}) % ({len} + ({len} == 0)))"
                        ),
                    }
                };
                self.out.line(format!("{dst} = {saved};"));
            }
            StmtKind::Call {
                dst,
                callee: Callee::Fn(id),
                args,
                ..
            } => {
                let path = self.route.and_then(|context| {
                    let f = &self.program.fns[id.index()];
                    if let Path::Loan(outer) = context {
                        if let Some(inner) = self.routes.forward(self.program, *id, args, outer) {
                            return Some(Path::Loan(inner));
                        }
                        if args.iter().any(|a| crate::copy_crc::borrows(a, outer.dst)) {
                            if f.effects.is_empty()
                                && f.intrinsic.is_none()
                                && self.reuse.slots(id.index()).is_empty()
                            {
                                if let Some(inner) = Routes::through_mutable(f, args, outer) {
                                    return Some(Path::Loan(inner));
                                }
                            }
                            self.out.line("mk_commit_copy(pending);");
                            return None;
                        }
                    }
                    if f.intrinsic.is_none() && f.effects.is_empty() {
                        if self.mode == Mode::Release {
                            return None;
                        }
                        if self.reuse.slots(id.index()).is_empty() {
                            return Some(Path::OnFault);
                        }
                    }
                    self.out.line("mk_commit_copy(pending);");
                    None
                });
                self.call(
                    *dst,
                    *id,
                    args,
                    stmt.site,
                    span,
                    path.map(|r| (r, "pending")),
                )?;
            }
            StmtKind::If {
                cond,
                then_block,
                else_block,
            } => {
                let (_, cond) = self.operand(cond, span)?;
                self.out.begin(&format!("if ({cond})"));
                self.block(then_block)?;
                self.out.end();
                if !else_block.is_empty() {
                    self.out.begin("else");
                    self.block(else_block)?;
                    self.out.end();
                }
            }
            StmtKind::Switch { scrutinee, arms } => self.switch(scrutinee, arms, span)?,
            StmtKind::While {
                head, cond, body, unroll, ..
            } => {
                // The recipes for executables admit only their fixed preludes.
                if self.library && self.mode == Mode::Release && self.route.is_none() && self.fold.is_none() {
                    if let Some(plan) = stream_prefix::analyze(self.program, self.func, head, cond, body) {
                        self.skip_common_prefix(&plan, span)?;
                        // Only a first difference or an out-of-range stream is left.
                        return self.loop_02(stmt.site, head, cond, body, span);
                    }
                }
                let unroll = *unroll || self.inferred_loop == Some(stmt.site);
                // A folded body cannot return from inside a group of elements.
                let plain = !self.profile_02
                    || (self.fold.is_none()
                        && crate::profile::plain_loop(self.program, self.func, head, body));
                let scalar = |this: &mut Self| {
                    if plain {
                        this.emit_loop(head, cond, body, span, unroll)
                    } else {
                        this.loop_02(stmt.site, head, cond, body, span)
                    }
                };
                if !self.range_guards && !plain {
                    return scalar(self);
                }
                // A 0.2 program keeps the guarded map. The C compiler vectorizes it with its
                // own overlap test, and short maps avoid the startup cost of a bulk kernel.
                if !self.profile_02 {
                    if let Some(plan) = crate::parallel_loops::LoopPlan::analyze(
                        self.func, head, cond, body, self.mode, Some(self.tables),
                    ) {
                        self.out.line(plan.emit(self.kernels));
                        return scalar(self);
                    }
                }
                let checks = crate::range_checks::analyze(self.func, head, cond, body);
                // A specialized loop has its own guards and leaves a short scalar tail.
                if plain
                    && self.mode == Mode::Release
                    && self.route.is_none()
                    && !is_grouped_count(self.func, head, cond, body)
                    && !slice_compare::is_grouped_comparison(self.func, head, cond, body)
                    && crate::byte_scan::recognize(self.func, head, cond, body).is_none()
                {
                    let covered = checks.as_ref().map(|c| c.sites.clone()).unwrap_or_default();
                    if let Some((guard, sites)) = self.cursor_bounds(head, cond, body, &covered, span)? {
                        let first = checks.as_ref().and_then(|c| c.guard.clone());
                        let guards: Vec<_> = first.into_iter().chain([guard]).collect();
                        self.out.begin(&format!("if ({})", guards.join(" && ")));
                        let previous = std::mem::replace(&mut self.in_range, covered);
                        self.in_range.extend(sites);
                        scalar(self)?;
                        self.in_range = previous;
                        self.out.end();
                        self.out.begin("else");
                        self.guarded_loop(checks, scalar)?;
                        self.out.end();
                        return Ok(());
                    }
                }
                self.guarded_loop(checks, scalar)?;
            }
            StmtKind::Return { value } => {
                let ret = match value {
                    Some(op) => self.operand(op, span)?.1,
                    None => "(mk_unit){0}".to_owned(),
                };
                if self.fold.is_some() {
                    self.out.line(format!("mk_result = {ret}; goto mk_ascend;"));
                } else if !self.owned.is_empty() {
                    // The exit releases the slots, so a returned one is emptied instead of
                    // being counted twice.
                    self.out.line(format!("mk_result = {ret};"));
                    match value {
                        Some(Operand::Copy(id) | Operand::Move(id)) if self.owned.contains(id) => {
                            let name = self.layout.name(&self.func.ret, span)?;
                            self.out.line(format!("{ret} = ({name}){{0}};"));
                        }
                        Some(op) => self.own(op, span)?,
                        None => {}
                    }
                    self.out.line("goto mk_exit;");
                } else {
                    if let Some(op) = value {
                        self.own(op, span)?;
                    }
                    self.out.line(format!("return {ret};"));
                }
            }
            StmtKind::Unreachable if self.mode == Mode::Checked => {
                self.fault(stmt, "unreachable", None)?
            }
            StmtKind::Unreachable => {
                let ret = self.layout.name(&self.func.ret, span)?;
                if self.owned.is_empty() {
                    self.out.line(format!("return ({ret}){{0}};"));
                } else {
                    self.out.line("goto mk_exit;");
                }
            }
            StmtKind::Ghost(_) => {}
            StmtKind::Break { .. }
            | StmtKind::Continue { .. }
            | StmtKind::VariantCheck { .. }
            | StmtKind::RangeCheck { .. }
            | StmtKind::Drop { .. }
            | StmtKind::Spawn { .. }
            | StmtKind::WithLock { .. } => self.statement_02(stmt)?,
        }
        Ok(())
    }

    /// Select between a loop without the covered checks and the original loop.
    fn guarded_loop(
        &mut self,
        checks: Option<crate::range_checks::RangeChecks>,
        scalar: impl Fn(&mut Self) -> GenResult<()>,
    ) -> GenResult<()> {
        let Some(checks) = checks else { return scalar(self) };
        if let Some(guard) = &checks.guard {
            self.out.begin(&format!("if ({guard})"));
        }
        let previous = std::mem::replace(&mut self.in_range, checks.sites);
        scalar(self)?;
        self.in_range = previous;
        if checks.guard.is_some() {
            self.out.end();
            self.out.begin("else");
            scalar(self)?;
            self.out.end();
        }
        Ok(())
    }

    fn emit_loop(
        &mut self,
        head: &Block,
        cond: &Operand,
        body: &Block,
        span: Span,
        unroll: bool,
    ) -> GenResult<()> {
        if self.route.is_none() {
            self.sum_slice_groups(head, cond, body, span)?;
            self.count_integer_groups(head, cond, body, span)?;
            self.compare_slice_groups(head, cond, body, span)?;
        }
        let scan = crate::byte_scan::recognize(self.func, head, cond, body)
            .filter(|_| !matches!(self.route, Some(Path::Loan(_))));
        use crate::byte_scan::{ByteTest, Predicate, Scan};
        if let Some(
            scan @ Scan {
                predicate: Predicate::FirstHit { op, threshold },
                ..
            },
        ) = &scan
        {
            let data = scan.data.0;
            let i = scan.index.0;
            let end = &scan.end;
            let len = format!("v{data}->len");
            if scan.element.bits() == 8 && *op == BinOp::Eq {
                let bound = if *end == len {
                    String::new()
                } else {
                    format!("{end} <= {len} && ")
                };
                self.out.begin(&format!(
                    "if (v{i} < {end} && {bound}{end} - v{i} > 32 && v{data}->data[v{i}] != {threshold})"
                ));
                self.out.line(format!(
                    "uint64_t delimiter = UINT64_C(0x0101010101010101) * {threshold};"
                ));
                self.skip_byte_groups(scan, &ByteTest::Equal);
                self.out.end();
            } else {
                // Execute the first iteration, including bindings a hit may
                // return, before attempting to read a complete in-range group.
                self.out.begin(&format!("if (v{i} < {end})"));
                self.block(head)?;
                self.block(body)?;
                if *end != len {
                    self.out.begin(&format!("if ({end} <= {len})"));
                }
                if scan.element.bits() == 8 && *op == BinOp::Ne {
                    self.out.line(format!(
                        "uint64_t delimiter = UINT64_C(0x0101010101010101) * {threshold};"
                    ));
                    self.skip_byte_groups(scan, &ByteTest::FirstMismatch);
                } else {
                    self.skip_word_groups(scan, threshold, *op);
                }
                if *end != len {
                    self.out.end();
                }
                self.out.end();
            }
        }
        if unroll && self.mode == Mode::Release {
            *self.needs_unroll = true;
            self.out.line("MK_UNROLL_LOOP");
        }
        self.out.begin("for (;;)");
        self.block(head)?;
        let (_, condition) = self.operand(cond, span)?;
        self.out.line(format!("if (!({condition})) break;"));
        if let Some(
            scan @ Scan {
                predicate: Predicate::ByteGroup(test),
                ..
            },
        ) = &scan
        {
            self.out
                .begin(&format!("if ({} <= v{}->len)", scan.end, scan.data.0));
            self.skip_byte_groups(scan, test);
            self.out.end();
        }
        self.block(body)?;
        self.out.end();
        Ok(())
    }

    /// Compare complete, in-range groups using the element's native C type.
    /// A group containing any hit is left to the original loop so its first
    /// return, cursor convention and all live temporaries are preserved.
    fn skip_word_groups(&mut self, scan: &crate::byte_scan::Scan, needle: &str, op: BinOp) {
        let i = scan.index.0;
        let data = scan.data.0;
        let end = &scan.end;
        let lanes = 512 / scan.element.bits();
        // Leave one scalar iteration even after a wholly hit-free group.
        self.out.begin(&format!("while ({end} - v{i} > {lanes})"));
        self.out.line("uint8_t word_hit = 0;");
        let value = format!("v{data}->data[v{i} + k]");
        let comparison = match op {
            BinOp::Eq => format!("{value} == {needle}"),
            BinOp::Ne => format!("{value} != {needle}"),
            _ => integer::binary(op, scan.element, &value, needle).value,
        };
        self.out.line(format!(
            "for (unsigned k = 0; k < {lanes}; ++k) word_hit |= {comparison};"
        ));
        self.out.line("if (word_hit) break;");
        self.out.line(format!("v{i} += {lanes};"));
        self.out.end();
    }

    fn skip_byte_groups(
        &mut self,
        scan: &crate::byte_scan::Scan,
        test: &crate::byte_scan::ByteTest,
    ) {
        let i = scan.index.0;
        let data = scan.data.0;
        let end = &scan.end;
        let skip_words = |out: &mut Code, count| {
            out.line(format!("uint64_t words[{count}];"));
            out.line(format!(
                "__builtin_memcpy(words, v{data}->data + v{i}, sizeof words);"
            ));
            if matches!(
                test,
                crate::byte_scan::ByteTest::Equal | crate::byte_scan::ByteTest::FirstMismatch
            ) {
                out.line(format!(
                    "for (unsigned j = 0; j < {count}; ++j) words[j] ^= delimiter;"
                ));
            }
            out.line(format!("if ({}) break;", test.affected(count)));
            out.line(format!("v{i} += {};", count * 8));
        };
        // Leave at least one original iteration to initialize all live Core slots.
        self.out.begin(&format!("while ({end} - v{i} > 16)"));
        skip_words(self.out, 2);
        self.out.begin(&format!("while ({end} - v{i} > 64)"));
        skip_words(self.out, 8);
        self.out.end();
        self.out.end();
    }

    fn initialize(&mut self, dst: LocalId, rv: &Rvalue, stmt: &Stmt) -> GenResult<()> {
        if self.tables.contains(dst) { return Ok(()); }
        if let Rvalue::Use(Operand::Copy(src)) = rv {
            if self.call_results.target(*src) == Some(dst) {
                return Ok(());
            }
        }
        let span = stmt.span;
        let (ty, target) = self.slot(dst, span)?;
        let ty = ty.clone();
        let name = self.layout.name(&ty, span)?;
        // A big integer that this statement computes is owned by nothing else yet.
        let mut fresh = false;
        let value = match rv {
            Rvalue::Coerce(o) if ty.base(self.program).is_big() => {
                let (from, x) = self.operand(o, span)?;
                let from = from.base(self.program).clone();
                let (value, negative) = match from {
                    Ty::Int(t) => {
                        fresh = true;
                        (crate::bigint::widen(t, &x), t.signed().then(|| crate::bigint::negative(t, &x)))
                    }
                    Ty::BigInt => (x.clone(), Some(format!("mk_big_negative({x})"))),
                    _ => (x, None),
                };
                let mut faults = Vec::new();
                if let (Ty::BigUint, Some(negative)) = (ty.base(self.program), negative) {
                    faults.push(("overflow", negative));
                }
                let value = self.operation(stmt, Operation { value, faults })?;
                self.own(o, span)?;
                value
            }
            Rvalue::Use(o) | Rvalue::Coerce(o) => {
                self.own(o, span)?;
                self.operand(o, span)?.1
            }
            Rvalue::Load(p) => {
                let (ty, value) = self.place(p, span)?;
                if let Some(keep) = self.extra.glue.keep(self.layout, &ty, &value, span)? {
                    self.out.line(keep);
                }
                value
            }
            Rvalue::Len(p) => self.length(p, span)?.0,
            Rvalue::Unary { op, arg } => {
                let (ty, a) = self.operand(arg, span)?;
                match op {
                    UnOp::Not => format!("!({a})"),
                    UnOp::Neg | UnOp::BitNot if ty.base(self.program).is_big() => {
                        fresh = true;
                        if *op == UnOp::Neg { format!("mk_big_neg({a})") } else { format!("mk_big_not({a})") }
                    }
                    UnOp::Neg | UnOp::BitNot => {
                        let int = self.int_ty(&ty, span)?;
                        let operation = if *op == UnOp::Neg {
                            integer::neg(int, &a)
                        } else {
                            integer::bit_not(int, &a)
                        };
                        self.operation(stmt, operation)?
                    }
                }
            }
            Rvalue::Binary { op, lhs, rhs } => {
                let (left_ty, a) = self.operand(lhs, span)?;
                let (_, b) = self.operand(rhs, span)?;
                if matches!(op, BinOp::Eq | BinOp::Ne) {
                    let same = self.layout.equality(&left_ty, &a, &b, span)?;
                    if *op == BinOp::Eq {
                        same
                    } else {
                        format!("!({same})")
                    }
                } else if left_ty.base(self.program).is_big() {
                    let unsigned = *left_ty.base(self.program) == Ty::BigUint;
                    let outcome = crate::bigint::binary(*op, unsigned, &a, &b)
                        .ok_or_else(|| bad_core(span, "invalid arbitrary-precision operation"))?;
                    match outcome {
                        crate::bigint::Outcome::Fresh(op) => {
                            fresh = true;
                            self.operation(stmt, op)?
                        }
                        crate::bigint::Outcome::Scalar(op) => self.operation(stmt, op)?,
                    }
                } else {
                    let int = self.int_ty(&left_ty, span)?;
                    self.operation(stmt, integer::binary(*op, int, &a, &b))?
                }
            }
            Rvalue::Cast { arg, to, wrapping } => {
                let (from, a) = self.operand(arg, span)?;
                if from.base(self.program).is_big() {
                    self.layout.wide |= to.is_wide();
                    self.operation(stmt, crate::bigint::narrow(*to, &a))?
                } else {
                    let int = self.int_ty(&from, span)?;
                    self.operation(stmt, integer::cast(int, *to, *wrapping, &a))?
                }
            }
            Rvalue::Struct { fields, .. } | Rvalue::Array(fields) => {
                let fields = self.owned_operands(fields, span)?;
                if fields.is_empty() {
                    format!("({name}){{0}}")
                } else if matches!(rv, Rvalue::Array(_)) {
                    format!("({name}){{ .data = {{ {} }} }}", fields.join(", "))
                } else {
                    format!("({name}){{ {} }}", fields.join(", "))
                }
            }
            Rvalue::Repeat { elem, len } => {
                let (_, a) = self.operand(elem, span)?;
                if *len > 0 {
                    self.vacate(&ty, &target, span)?;
                    self.out
                        .begin(&format!("for (size_t i = 0; i < {len}; ++i)"));
                    self.own(elem, span)?;
                    self.out.line(format!("{target}.data[i] = {a};"));
                    self.out.end();
                    return Ok(());
                }
                // Core already evaluated the element, including for an empty repeat.
                format!("({name}){{0}}")
            }
            Rvalue::Some(_) if self.layout.niche(&ty) => match self.rvalue_02(&ty, &target, rv, stmt)? {
                Some(value) => value,
                None => return Ok(()),
            },
            Rvalue::Some(payload) => {
                self.own(payload, span)?;
                format!("({name}){{ .tag = 1, .value = {} }}", self.operand(payload, span)?.1)
            }
            Rvalue::None => format!("({name}){{0}}"),
            Rvalue::Variant { index, fields, .. } if fields.is_empty() => format!("({name}){{ .tag = UINT32_C({index}) }}"),
            Rvalue::Variant { .. } | Rvalue::Tag(_) | Rvalue::Unbox(_) | Rvalue::Unpack(_) => match self.rvalue_02(&ty, &target, rv, stmt)? {
                Some(value) => value,
                None => return Ok(()),
            },
        };
        if fresh {
            self.out.line(format!("mk_big_take(&{target}, {value});"));
            return Ok(());
        }
        // The value's operands are other slots, or `target` itself with a count of its own.
        self.vacate(&ty, &target, span)?;
        self.out.line(format!("{target} = {value};"));
        Ok(())
    }

    /// Declare the exit of a function that owns slots of managed types.
    fn enter(&mut self, body: &Block) -> GenResult<()> {
        let kept = crate::bigint::kept_parameters(self.program, self.func, body);
        for &id in &kept {
            let (ty, slot) = self.slot(id, self.func.span)?;
            let ty = ty.clone();
            if let Some(keep) = self.extra.glue.keep(self.layout, &ty, &slot, self.func.span)? {
                self.out.line(keep);
            }
        }
        self.owned = kept;
        for (i, local) in self.func.locals.iter().enumerate().skip(self.func.params.len()) {
            if !local.ghost && crate::bigint::managed(self.program, &local.ty) {
                self.owned.push(LocalId(i as u32));
            }
        }
        if !self.owned.is_empty() {
            let ret = self.layout.name(&self.func.ret, self.func.span)?;
            self.out.line(format!("{ret} mk_result = {{0}};"));
        }
        Ok(())
    }

    /// Return a scalar from code that has no Core statement of its own.
    fn return_scalar(&self, value: &str) -> String {
        if self.owned.is_empty() {
            format!("return {value};")
        } else {
            format!("{{ mk_result = {value}; goto mk_exit; }}")
        }
    }

    fn leave(&mut self) -> GenResult<()> {
        if self.owned.is_empty() {
            return Ok(());
        }
        // A body that never returns still names the label.
        self.out.line("goto mk_exit;");
        self.out.line("mk_exit: ;");
        for id in self.owned.clone() {
            let (ty, slot) = self.slot(id, self.func.span)?;
            let ty = ty.clone();
            self.vacate(&ty, &slot, self.func.span)?;
        }
        self.out.line("return mk_result;");
        Ok(())
    }

    /// Count the copy of a managed operand that a new slot is about to hold. A literal is
    /// not counted, and a value of any other type is moved.
    pub(super) fn own(&mut self, operand: &Operand, span: Span) -> GenResult<()> {
        if let Operand::Copy(id) | Operand::Move(id) = operand {
            let (ty, slot) = self.slot(*id, span)?;
            let ty = ty.clone();
            if let Some(keep) = self.extra.glue.keep(self.layout, &ty, &slot, span)? {
                self.out.line(keep);
            }
        }
        Ok(())
    }

    /// The operands' values, each owned by the aggregate they are about to form.
    pub(super) fn owned_operands(&mut self, operands: &[Operand], span: Span) -> GenResult<Vec<String>> {
        operands
            .iter()
            .map(|o| {
                self.own(o, span)?;
                Ok(self.operand(o, span)?.1)
            })
            .collect()
    }

    /// Release the value of a managed slot that the next store replaces.
    pub(super) fn vacate(&mut self, ty: &Ty, slot: &str, span: Span) -> GenResult<()> {
        if crate::bigint::managed(self.program, ty) {
            if let Some(release) = self.extra.glue.release(self.layout, ty, slot, span)? {
                self.out.line(release);
            }
        }
        Ok(())
    }

    /// Store or discard an owned result. Its expression can still read the old slot.
    pub(super) fn deliver(&mut self, target: Option<&str>, ty: &Ty, value: &str, span: Span) -> GenResult<()> {
        if !crate::bigint::managed(self.program, ty) {
            self.out.line(match target {
                Some(t) => format!("{t} = {value};"),
                None => format!("(void){value};"),
            });
            return Ok(());
        }
        let name = self.layout.name(ty, span)?;
        self.out.begin("");
        self.out.line(format!("{name} fresh = {value};"));
        match target {
            Some(t) => {
                self.vacate(ty, t, span)?;
                self.out.line(format!("{t} = fresh;"));
            }
            None => self.vacate(ty, "fresh", span)?,
        }
        self.out.end();
        Ok(())
    }

    fn int_ty(&self, ty: &Ty, span: Span) -> GenResult<IntTy> {
        ty.as_int(self.program)
            .ok_or_else(|| bad_core(span, "expected machine integer operand"))
    }

    fn operation(&mut self, stmt: &Stmt, operation: Operation) -> GenResult<String> {
        if self.mode == Mode::Checked && !self.in_range.contains(&stmt.site) {
            for (class, predicate) in operation.faults {
                self.fault(stmt, class, Some(predicate))?;
            }
        }
        Ok(operation.value)
    }

    fn fault(&mut self, stmt: &Stmt, class: &str, predicate: Option<String>) -> GenResult<()> {
        let span = stmt.span;
        let status = match class {
            "bounds" => 101,
            "overflow" => 102,
            "div_zero" => 103,
            "shift" => 104,
            "unreachable" => 105,
            // [0.2] A payload read of a variant the value does not hold.
            "variant" => 106,
            _ => return Err(bad_core(span, "unknown executable fault class")),
        };
        let location = if span.is_dummy() {
            "<generated>".to_owned()
        } else {
            let path = self
                .program
                .files
                .get(span.file.0 as usize)
                .ok_or_else(|| bad_core(span, "unknown span file"))?;
            format!("{path}:{}..{}", span.lo, span.hi)
        };
        // Each executable statement raises at most one obligation of each fault class.
        let message = format!("{}#s{}.{class}.1 {location}\n", self.func.name, stmt.site.0);
        if let Some(condition) = &predicate {
            self.out.begin(&format!("if ({condition})"));
        }
        if self.route.is_some() {
            self.out.line("mk_commit_copy(pending);");
        }
        *self.needs_checked_fault = true;
        self.out.line(format!(
            "mk_checked_fault({}, {}, {status});",
            c_bytes(message.as_bytes()),
            message.len()
        ));
        if predicate.is_some() {
            self.out.end();
        }
        Ok(())
    }

    fn switch(&mut self, scrutinee: &Operand, arms: &[SwitchArm], span: Span) -> GenResult<()> {
        let (ty, value) = self.operand(scrutinee, span)?;
        if arms.is_empty() {
            return Err(bad_core(span, "empty switch"));
        }
        // The last arm covers every remaining value. Emitting it unconditionally also
        // makes exhaustive returns visible to a C compiler with no Core type information.
        for (i, arm) in arms.iter().enumerate() {
            let prefix = if i + 1 == arms.len() {
                if i == 0 {
                    String::new()
                } else {
                    "else".to_owned()
                }
            } else {
                let test = match &arm.pattern {
                    Pattern::Some(_) if self.profile_02 => self.tag_test(&ty, &value, 1, span)?,
                    Pattern::None if self.profile_02 => self.tag_test(&ty, &value, 0, span)?,
                    Pattern::Variant(n) | Pattern::Bind { variant: n, .. } if self.profile_02 => {
                        self.tag_test(&ty, &value, *n, span)?
                    }
                    Pattern::Some(_) => format!("({value}).tag"),
                    Pattern::None => format!("!({value}).tag"),
                    Pattern::Variant(n) => format!("({value}).tag == UINT32_C({n})"),
                    Pattern::Bool(b) => format!("({value}) == {}", u8::from(*b)),
                    Pattern::Int(decimal) if ty.base(self.program).is_big() => {
                        let constant = self.extra.integers.value(decimal, span)?;
                        format!("mk_big_cmp({value}, {constant}) == 0")
                    }
                    Pattern::Int(decimal) => {
                        let int = self.int_ty(&ty, span)?;
                        let bits = integer::literal(int, decimal)
                            .ok_or_else(|| bad_core(span, "invalid integer pattern"))?;
                        format!("({value}) == {bits}")
                    }
                    Pattern::Wildcard => {
                        return Err(bad_core(span, "wildcard before final switch arm"))
                    }
                    Pattern::Bind { .. } => return Err(unsupported(span, "binding patterns")),
                };
                let keyword = if i > 0 { "else if" } else { "if" };
                format!("{keyword} ({test})")
            };
            self.out.begin(&prefix);
            if self.profile_02 {
                match &arm.pattern {
                    Pattern::Some(bind) => self.bind_payload(scrutinee, &ty, &value, 1, &[*bind], span)?,
                    Pattern::Bind { variant, binds } => {
                        self.bind_payload(scrutinee, &ty, &value, *variant, binds, span)?
                    }
                    _ => {}
                }
            } else if let Pattern::Some(Some(id)) = arm.pattern {
                let (_, dst) = self.slot(id, span)?;
                self.out.line(format!("{dst} = ({value}).value;"));
            }
            self.block(&arm.body)?;
            self.out.end();
        }
        Ok(())
    }

    fn call(
        &mut self,
        dst: Option<LocalId>,
        id: FnId,
        args: &[Arg],
        site: Site,
        span: Span,
        route: Option<(Path, &str)>,
    ) -> GenResult<()> {
        let dst = dst.map(|d| self.call_results.target(d).unwrap_or(d));
        let f = self
            .program
            .fns
            .get(id.index())
            .ok_or_else(|| bad_core(span, "unknown callee"))?;
        if f.intrinsic == Some(Intrinsic::ReadByte) {
            self.out.begin("");
            if self.standalone {
                self.out.reads_owned_stdin = true;
                self.out.line("int byte = MK_STDIN_BYTE();");
            } else {
                self.out.line("int byte = fgetc(stdin);");
            }
            self.out.line(r#"if (byte == EOF && ferror(stdin)) { fputs("read_byte: stdin read failed\012", stderr); exit(EXIT_FAILURE); }"#);
            if let Some(dst) = dst {
                let (_, target) = self.slot(dst, span)?;
                let name = self.layout.name(&f.ret, span)?;
                self.out.line(format!("{target} = ({name}){{ .tag = byte != EOF, .value = byte == EOF ? 0 : (uint8_t)byte }};"));
            }
            self.out.end();
            return Ok(());
        }
        if let Some(Intrinsic::Host(op)) = f.intrinsic {
            if args.len() != op.params().len() { return Err(bad_core(span, "host call arity mismatch")); }
            let mut actual = Vec::new();
            for (a, kind) in args.iter().zip(op.params()) {
                match a {
                    Arg::Scratch(_) => return Err(bad_core(span, "scratch workspace passed to a host intrinsic")),
                    Arg::Const(n) if self.profile_02 => {
                        let (data, len) = self.constant_bytes(*n, span)?;
                        actual.push(data);
                        actual.push(len);
                    }
                    Arg::Const(_) => return Err(unsupported(span, "constant loans")),
                    Arg::Mut(p) | Arg::Shared(p) if self.profile_02 => {
                        let (_, data, len) = self.slice_parts(p, span)?;
                        actual.push(data);
                        actual.push(len);
                    }
                    Arg::Value(o) => {
                        let v = self.operand(o, span)?.1;
                        actual.push(if matches!(kind, HostParam::Handle) { format!("mk_i_signed({v}, 64)") } else { v });
                    }
                    Arg::Mut(p) | Arg::Shared(p) => {
                        let (ty, dst) = self.place(p, span)?;
                        match ty {
                            Ty::Array(_, n) => {
                                actual.push(if n == 0 { "(uint8_t *)0".to_owned() } else { format!("({dst}).data") });
                                actual.push(format!("UINT64_C({n})"));
                            }
                            Ty::Slice(_) => { actual.push(format!("({dst}).data")); actual.push(format!("({dst}).len")); }
                            _ => return Err(bad_core(span, "expected bytes in a native host call")),
                        }
                    }
                }
            }
            let lhs = match dst { Some(d) => format!("{} = (uint64_t)", self.slot(d, span)?.1), None => "(void)".into() };
            let supplied = match op {
                HostOp::Arg | HostOp::EnvGet => self.test_process,
                _ => self.test_world && crate::test_world::supplied(op),
            };
            let prefix = if supplied { "mk_test_" } else { "mk_" };
            self.out.line(format!("{lhs}{prefix}{}({});", op.name(), actual.join(", ")));
            return Ok(());
        }
        if let Some(intrinsic) = f.intrinsic {
            if intrinsic.is_02() {
                return self.intrinsic_02(intrinsic, f, dst, args, span);
            }
            return self.console(intrinsic, args, span);
        }
        let params: Vec<_> = f
            .params
            .iter()
            .filter(|p| p.mode != ParamMode::Ghost)
            .collect();
        if params.len() != args.len() {
            return Err(bad_core(span, "call arity mismatch"));
        }
        let has_scratch = args.iter().any(|arg| matches!(arg, Arg::Scratch(_)));
        if has_scratch {
            self.out.begin("");
        }
        let mut scratch = Vec::new();
        let mut actuals = Vec::new();
        for (arg, param) in args.iter().zip(params) {
            let formal = f
                .locals
                .get(param.local.index())
                .ok_or_else(|| bad_core(span, "unknown formal parameter"))?;
            let actual = match arg {
                Arg::Value(o) => self.operand(o, span)?.1,
                Arg::Const(_) | Arg::Shared(_) | Arg::Mut(_) if self.profile_02 => self.loan_02(arg, &formal.ty, span)?,
                Arg::Const(_) => return Err(unsupported(span, "constant loans")),
                Arg::Scratch(n) => {
                    if *n == 0 || *n > MAX_SCRATCH_BYTES || formal.ty != Ty::Slice(Box::new(Ty::Int(IntTy::U8))) {
                        return Err(bad_core(span, "invalid call-scoped host workspace"));
                    }
                    let index = actuals.len();
                    let descriptor = self.layout.name(&formal.ty, span)?;
                    self.out.line(format!("uint8_t *scratch{index} = calloc(UINT64_C({n}), 1);"));
                    self.out.line(format!("if (!scratch{index}) {{ fputs(\"scratch_bytes allocation failed\\012\", stderr); exit(EXIT_FAILURE); }}"));
                    scratch.push(index);
                    format!("&({descriptor}){{ .data = scratch{index}, .len = UINT64_C({n}) }}")
                }
                Arg::Shared(p) | Arg::Mut(p) => {
                    let (source_ty, place) = self.place(p, span)?;
                    if let (Ty::Array(element, n), Ty::Slice(_)) = (&source_ty, &formal.ty) {
                        let descriptor = self.layout.name(&formal.ty, span)?;
                        // Give an empty slice a live, aligned object of element type. This
                        // covers even a release call which violates its bounds proof.
                        let ptr = if *n == 0 {
                            format!("&({}){{0}}", self.layout.name(element, span)?)
                        } else {
                            format!("{place}.data")
                        };
                        format!("&({descriptor}){{ .data = {ptr}, .len = UINT64_C({n}) }}")
                    } else {
                        format!("&({place})")
                    }
                }
            };
            actuals.push(actual);
        }
        if let (Some(fold), Some(slot)) = (self.fold, dst) {
            if self.id == id {
                let (_, result) = self.slot(slot, span)?;
                fold.suspend(self.out, site, &actuals, &result);
                return Ok(());
            }
        }
        let plan = self.reuse.call(self.id.index(), site);
        let forward = plan.map_or(&[][..], |p| p.forward.as_slice());
        let prefix = if forward.iter().any(Option::is_some) {
            for slot in forward {
                actuals.push(match slot {
                    Some(i) => format!("cache{i}"),
                    None => "&(mk_predicate_cache){0}".to_owned(),
                });
            }
            "mk_reuse_fn"
        } else {
            "mk_fn"
        };
        let name = if let Some((path, state)) = route {
            self.requested.insert((id.index(), path));
            actuals.push(state.into());
            path.name(id)
        } else if self.projections.direct(self.id, site) {
            format!("mk_project_fn{}", id.0)
        } else {
            format!("{prefix}{}", id.0)
        };
        let call = format!("{name}({});", actuals.join(", "));
        if let Some(i) = plan.and_then(|p| p.cached) {
            self.out.begin(&format!("if (!cache{i}->ready)"));
            self.out.line(format!("cache{i}->value = {call}"));
            self.out.line(format!("cache{i}->ready = 1;"));
            self.out.end();
            if let Some(dst) = dst {
                let (_, target) = self.slot(dst, span)?;
                self.out.line(format!("{target} = cache{i}->value;"));
            }
        } else {
            let target = match dst {
                Some(id) => Some(self.slot(id, span)?.1),
                None => None,
            };
            let value = call.strip_suffix(';').expect("a call statement").to_owned();
            self.deliver(target.as_deref(), &f.ret, &value, span)?;
        }
        if has_scratch {
            for index in scratch {
                self.out.line(format!("free(scratch{index});"));
            }
            self.out.end();
        }
        Ok(())
    }

    fn write_decimal(&mut self, value: &Operand, span: Span, signed: bool, suffix: Option<u8>) -> GenResult<()> {
        let (_, value) = self.operand(value, span)?;
        let arguments = if signed {
            let negative = format!("mk_i_negative({value}, 64, 1)");
            format!("mk_i_magnitude({value}, 64, {negative}), {negative}")
        } else {
            format!("{value}, 0")
        };
        if let Some(byte) = suffix {
            self.decimal.with_byte = true;
            self.out.line(format!("mk_decimal_byte({arguments}, {byte});"));
        } else {
            self.decimal.plain = true;
            self.out.line(format!("mk_decimal({arguments});"));
        }
        Ok(())
    }

    fn write_bool(&mut self, operand: &Operand, span: Span, suffix: &[u8]) -> GenResult<()> {
        let (_, value) = self.operand(operand, span)?;
        let yes = [b"true".as_slice(), suffix].concat();
        let no = [b"false".as_slice(), suffix].concat();
        self.out.line(format!(
            "(void)fwrite(({value}) ? {} : {}, 1, ({value}) ? {} : {}, stdout);",
            c_bytes(&yes), c_bytes(&no), yes.len(), no.len()
        ));
        Ok(())
    }

    fn console(&mut self, op: Intrinsic, args: &[Arg], span: Span) -> GenResult<()> {
        let text = match (op, args) {
            (Intrinsic::PrintStr, [Arg::Value(Operand::Const(ConstVal::Bytes(bytes)))]) => format!(
                "(void)fwrite({}, 1, {}, stdout);",
                c_bytes(bytes),
                bytes.len()
            ),
            (Intrinsic::Println, []) => {
                "(void)fwrite(\"\\012\", 1, 1, stdout); (void)fflush(stdout);".to_owned()
            }
            (Intrinsic::PrintInt | Intrinsic::PrintUint, [Arg::Value(value)]) => {
                return self.write_decimal(value, span, op == Intrinsic::PrintInt, None);
            }
            (Intrinsic::PrintBool, [Arg::Value(o)]) => return self.write_bool(o, span, &[]),
            _ => return Err(bad_core(span, "invalid console intrinsic arguments")),
        };
        self.out.line(text);
        Ok(())
    }
}
