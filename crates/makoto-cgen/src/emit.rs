//! Statement-oriented translation of the executable portion of Core.
use crate::copy_crc::{Path, Route, Routes};
use crate::integer::{self, Operation};
use crate::layout::Layout;
use crate::{bad_core, unsupported, GenResult, Mode};
use makoto_base::Span;
use makoto_core::*;
use std::collections::BTreeSet;
use std::fmt::Write;

pub(crate) const MAIN_WITH_ARGS: &str = "int main(int argc, char **argv)";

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

const DECIMAL: &str = r#"static void mk_decimal(uint64_t magnitude, uint8_t negative) {
    unsigned char bytes[21];
    size_t i = sizeof bytes;
    do {
        bytes[--i] = (unsigned char)(0x30u + magnitude % UINT64_C(10));
        magnitude /= UINT64_C(10);
    } while (magnitude != 0);
    if (negative) bytes[--i] = 0x2d;
    (void)fwrite(bytes + i, 1, sizeof bytes - i, stdout);
}
"#;

#[derive(Default)]
struct Code {
    text: String,
    depth: usize,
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
    fn end(&mut self) {
        self.depth -= 1;
        self.line("}");
    }
}

pub(crate) fn translation_unit(program: &Program, mode: Mode, cases: &[FnId], library: Option<&BTreeSet<String>>) -> GenResult<String> {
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
    let mut layout = Layout::new(program);
    let mut declarations = String::new();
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
    if !host_ops.is_empty() {
        if mode != Mode::Checked { return Err(unsupported(Span::DUMMY, "native host calls require checked execution")); }
        declarations.push_str("extern void mk_os_init(int, char **);\n");
        for op in &host_ops {
            use HostParam::*;
            let args = op.params().iter().map(|p| match p {
                Byte => "uint8_t", Port => "uint16_t", U32 => "uint32_t", Word => "uint64_t",
                Handle => "int64_t", Bytes => "const uint8_t *, uint64_t", Buffer => "uint8_t *, uint64_t",
            }).collect::<Vec<_>>().join(", ");
            writeln!(declarations, "extern int64_t mk_{}({args});", op.name()).expect("String write");
        }
    }
    let mut code = Code::default();
    let mut decimal = false;
    let mut kernels = crate::parallel_loops::Kernels::default();
    let reuse = crate::predicate_reuse::Reuse::analyze(program);
    if (0..program.fns.len()).any(|i| !reuse.slots(i).is_empty()) {
        declarations.push_str("typedef struct { uint8_t ready, value; } mk_predicate_cache;\n");
    }
    let checksums: Vec<_> = program.fns.iter().map(crate::crc_loop::recognize).collect();
    let mut needs_utf8 = false;
    let mut needs_crc16 = false;
    let routes = Routes::analyze(program, &checksums, &reuse, mode);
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
        let ordinary = signature(&mut layout, func, id, 0, route)?;
        writeln!(declarations, "{ordinary};").expect("String write");
        let count = reuse.slots(index).len();
        if count == 0 {
            code.begin(&ordinary);
        } else {
            let shared = signature(&mut layout, func, id, count, None)?;
            writeln!(declarations, "{shared};").expect("String write");
            code.begin(&ordinary);
            let mut args: Vec<_> = func
                .params
                .iter()
                .filter(|p| p.mode != ParamMode::Ghost)
                .map(|p| format!("v{}", p.local.0))
                .collect();
            args.extend((0..count).map(|_| "&(mk_predicate_cache){0}".to_owned()));
            code.line(format!("return mk_reuse_fn{index}({});", args.join(", ")));
            code.end();
            code.begin(&shared);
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
                && matches!(local.ty, Ty::Slice(_))
            {
                let ty = layout.name(&local.ty, local.span)?;
                let id = param.local.0;
                code.line(format!("{ty} view{id} = *v{id};"));
                code.line(format!("v{id} = &view{id};"));
            }
        }
        for (i, local) in func.locals.iter().enumerate() {
            if local.ghost {
                continue;
            }
            if !func.params.iter().any(|p| p.local.index() == i) {
                if matches!(local.ty, Ty::Slice(_)) {
                    return Err(unsupported(local.span, "local slice bindings"));
                }
                let name = layout.name(&local.ty, local.span)?;
                code.line(format!("{name} v{i};"));
            }
            // Taking the address consumes no value, including for an uninitialized slot.
            code.line(format!("(void)&v{i};"));
        }
        let body = func
            .body
            .as_ref()
            .ok_or_else(|| bad_core(func.span, "missing function body"))?;
        if crate::utf8_words::recognize(program, id) {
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
        if crate::crc16::recognize(program, id) {
            needs_crc16 = true;
            let data = func.params[0].local.0;
            let end = func.params[1].local.0;
            // An oversized prefix must reach the original bounds fault and its site.
            code.line(format!("if (mk_ccitt_available && v{end} <= v{data}->len) return mk_crc16_ccitt(v{data}->data, v{end});"));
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
        let mut emitter = Function {
            program,
            layout: &mut layout,
            func,
            mode,
            out: &mut code,
            decimal: &mut decimal,
            in_range: Default::default(),
            kernels: &mut kernels,
            checksums: &checksums,
            reuse: &reuse,
            routes: &routes,
            requested: &mut requested,
            route,
            id,
        };
        emitter.block(body)?;
        code.end();
    }
    if let Some(modules) = library {
        if !host_ops.is_empty() {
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
        code.begin(if cases.is_empty() && host_ops.is_empty() {
            "int main(void)"
        } else {
            MAIN_WITH_ARGS
        });
        if !host_ops.is_empty() { code.line("mk_os_init(argc, argv);"); }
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
    Ok([
        HEADER,
        &algorithms,
        &kernels.prelude(),
        &layout.definitions,
        &declarations,
        &integer::prelude(&code.text),
        &layout.helpers,
        if decimal { DECIMAL } else { "" },
        &code.text,
    ]
    .join("\n"))
}


fn public_functions<'a>(
    program: &'a Program,
    modules: &'a BTreeSet<String>,
) -> impl Iterator<Item = (usize, &'a Func)> {
    program.fns.iter().enumerate().filter(move |(_, f)| {
        f.public && !f.test && f.intrinsic.is_none() && modules.contains(&f.name.module)
    })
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

fn public_symbol(package: &str, name: &QName) -> String {
    format!("makoto_{}_{}{}_{}", package_component(package), name.module.len(), name.module, name.name)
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

pub(crate) fn library_header(program: &Program, modules: &BTreeSet<String>) -> GenResult<String> {
    let mut layout = Layout::new(program);
    let mut declarations = String::new();
    for (_, func) in public_functions(program, modules) {
        let signature = public_signature(&mut layout, func, &public_symbol(&program.package, &func.name))?;
        writeln!(declarations, "{signature};").expect("String write");
    }
    // Each library has a separate type table. Qualify its type names so headers from
    // different packages can be consumed together even when both contain e.g. mk_s0.
    let prefix = format!("makoto_{}_", package_component(&program.package));
    let qualify = |line: &str| {
        line.split_inclusive(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
            .map(|token| token.strip_prefix("mk_").map_or_else(|| token.to_owned(), |ty| format!("{prefix}{ty}")))
            .collect::<String>()
    };
    let guard = format!("MAKOTO_HEADER_{}", package_component(&program.package));
    Ok(format!("#ifndef {guard}\n#define {guard}\n{HEADER}{}{}#endif\n",
        qualify(&layout.definitions), qualify(&declarations)))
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
        if matches!(local.ty, Ty::Slice(_)) && param.mode == ParamMode::Value {
            return Err(unsupported(local.span, "slices passed by value"));
        }
        let name = layout.name(&local.ty, local.span)?;
        let pointer = if matches!(param.mode, ParamMode::Ref | ParamMode::RefMut) {
            "*"
        } else {
            ""
        };
        let qualifier = if public && param.mode == ParamMode::Ref { "const " } else { "" };
        params.push(format!("{qualifier}{name} {pointer}v{}", param.local.0));
    }
    Ok(params)
}

fn signature(
    layout: &mut Layout<'_>,
    func: &Func,
    id: FnId,
    caches: usize,
    route: Option<Path>,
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
    let prefix = if caches == 0 { "mk_fn" } else { "mk_reuse_fn" };
    let name = route.map_or_else(|| format!("{prefix}{}", id.0), |r| r.name(id));
    Ok(format!("static {result} {name}({params})"))
}

// Fixed-width octal escapes encode every byte, including NUL, independently of the
// compiler execution character set, preprocessing trigraphs and adjacent digits.
fn c_bytes(bytes: &[u8]) -> String {
    let mut text = String::from("\"");
    for byte in bytes {
        write!(text, "\\{byte:03o}").expect("String write");
    }
    text.push('"');
    text
}

struct Function<'p, 'e> {
    program: &'p Program,
    layout: &'e mut Layout<'p>,
    func: &'p Func,
    mode: Mode,
    out: &'e mut Code,
    decimal: &'e mut bool,
    in_range: std::collections::BTreeSet<Site>,
    kernels: &'e mut crate::parallel_loops::Kernels,
    checksums: &'e [Option<crate::crc_loop::CrcRange>],
    reuse: &'e crate::predicate_reuse::Reuse,
    routes: &'e Routes,
    requested: &'e mut BTreeSet<(usize, Path)>,
    route: Option<Path>,
    id: FnId,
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
        let name = if indirect {
            format!("(*v{})", id.0)
        } else {
            format!("v{}", id.0)
        };
        Ok((&slot.ty, name))
    }

    fn operand(&self, operand: &Operand, span: Span) -> GenResult<(Ty, String)> {
        match operand {
            Operand::Copy(id) | Operand::Move(id) => {
                self.slot(*id, span).map(|(t, s)| (t.clone(), s))
            }
            Operand::Const(ConstVal::Bool(b)) => Ok((Ty::Bool, u8::from(*b).to_string())),
            Operand::Const(ConstVal::Unit) => Ok((Ty::Unit, "(mk_unit){0}".to_owned())),
            Operand::Const(ConstVal::Int { ty, value }) => integer::literal(*ty, value)
                .map(|text| (Ty::Int(*ty), text))
                .ok_or_else(|| bad_core(span, "invalid integer constant")),
            Operand::Const(ConstVal::Bytes(_)) => {
                Err(bad_core(span, "byte literal outside print_str"))
            }
        }
    }

    fn place(&mut self, place: &Place, span: Span) -> GenResult<(Ty, String)> {
        let (root_ty, mut expr) = self.slot(place.local, span)?;
        let mut ty = root_ty.clone();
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
                    let (_, subscript) = self.slot(*i, span)?;
                    expr.push_str(&format!(".data[{subscript}]"));
                    ty = *elem.clone();
                }
                _ => return Err(bad_core(span, "invalid place projection")),
            }
        }
        Ok((ty, expr))
    }

    fn length(&mut self, place: &Place, span: Span) -> GenResult<(String, Option<u32>)> {
        let (ty, expr) = self.place(place, span)?;
        match ty {
            Ty::Array(_, n) => Ok((format!("UINT64_C({n})"), Some(n))),
            Ty::Slice(_) => Ok((format!("{expr}.len"), None)),
            _ => Err(bad_core(span, "expected array or slice place")),
        }
    }

    fn block(&mut self, block: &[Stmt]) -> GenResult<()> {
        let mut remaining = block;
        while let Some((stmt, rest)) = remaining.split_first() {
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
                if self.route.is_none() && self.fuse_copy_crc(stmt, next)? {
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
            crate::parallel_loops::LoopPlan::analyze(self.func, head, cond, body, self.mode)
        else {
            return Ok(false);
        };
        let start = self.operand(start, call.span)?.1;
        let end = self.operand(end, call.span)?.1;
        let Some((guard, advance)) = plan.checksum_copy(data.local, &start, &end, *dst) else {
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
                    head, cond, body, ..
                } => {
                    let plan = crate::parallel_loops::LoopPlan::analyze(
                        self.func, head, cond, body, self.mode,
                    );
                    if let Some(shift) =
                        plan.as_ref().and_then(|plan| plan.shift_pending(route.dst))
                    {
                        self.out.line(shift);
                    } else if route.src.is_none() {
                        // Arbitrary loop bodies may access the pending region or fault.
                        // Instrument ordinary accesses and bypass unchecked bulk readers.
                        return self.emit_loop(head, cond, body, span);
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
                let (_, target) = self.place(place, span)?;
                let (_, value) = self.operand(src, span)?;
                if target != value {
                    self.out.line(format!("{target} = {value};"));
                }
            }
            StmtKind::BoundsCheck { dst, index, place } => {
                let (_, dst) = self.slot(*dst, span)?;
                let (_, index) = self.operand(index, span)?;
                let (len, fixed) = self.length(place, span)?;
                let saved = if self.in_range.contains(&stmt.site) {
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
                head, cond, body, ..
            } => {
                if let Some(plan) =
                    crate::parallel_loops::LoopPlan::analyze(self.func, head, cond, body, self.mode)
                {
                    self.out.line(plan.emit(self.kernels));
                } else if let Some(checks) =
                    crate::range_checks::analyze(self.func, head, cond, body)
                {
                    self.out.begin(&format!("if ({})", checks.guard));
                    let previous = std::mem::replace(&mut self.in_range, checks.sites);
                    self.emit_loop(head, cond, body, span)?;
                    self.in_range = previous;
                    self.out.end();
                    self.out.begin("else");
                    self.emit_loop(head, cond, body, span)?;
                    self.out.end();
                    return Ok(());
                }
                self.emit_loop(head, cond, body, span)?;
            }
            StmtKind::Return { value } => {
                let ret = match value {
                    Some(op) => self.operand(op, span)?.1,
                    None => "(mk_unit){0}".to_owned(),
                };
                self.out.line(format!("return {ret};"));
            }
            StmtKind::Unreachable if self.mode == Mode::Checked => {
                self.fault(stmt, "unreachable", None)?
            }
            StmtKind::Unreachable => {
                let ret = self.layout.name(&self.func.ret, span)?;
                self.out.line(format!("return ({ret}){{0}};"));
            }
            StmtKind::Ghost(_) => {}
        }
        Ok(())
    }

    fn emit_loop(
        &mut self,
        head: &Block,
        cond: &Operand,
        body: &Block,
        span: Span,
    ) -> GenResult<()> {
        self.out.begin("for (;;)");
        self.block(head)?;
        let (_, condition) = self.operand(cond, span)?;
        self.out.line(format!("if (!({condition})) break;"));
        if let Some(scan) = crate::byte_scan::recognize(self.func, head, cond, body)
            .filter(|_| !matches!(self.route, Some(Path::Loan(_))))
        {
            let i = scan.index.0;
            let data = scan.data.0;
            let end = scan.end;
            // Leave one iteration for the ordinary body so every live Core
            // binding, including the last checked index, has the original value.
            self.out.begin(&format!("if ({end} <= v{data}->len)"));
            self.out.begin(&format!("while ({end} - v{i} > 16)"));
            let skip_words = |out: &mut Code, count| {
                out.line(format!("uint64_t words[{count}];"));
                out.line(format!(
                    "__builtin_memcpy(words, v{data}->data + v{i}, sizeof words);"
                ));
                out.line(format!("if ({}) break;", scan.predicate.affected(count)));
                out.line(format!("v{i} += {};", count * 8));
            };
            // Probe the small group first. Use wider loads for a continuing
            // run, then locate its first affected byte in order.
            skip_words(self.out, 2);
            self.out.begin(&format!("while ({end} - v{i} > 64)"));
            skip_words(self.out, 8);
            self.out.end();
            self.out.end();
            self.out.end();
        }
        self.block(body)?;
        self.out.end();
        Ok(())
    }

    fn initialize(&mut self, dst: LocalId, rv: &Rvalue, stmt: &Stmt) -> GenResult<()> {
        let span = stmt.span;
        let (ty, target) = self.slot(dst, span)?;
        let ty = ty.clone();
        let name = self.layout.name(&ty, span)?;
        let value = match rv {
            Rvalue::Use(o) | Rvalue::Coerce(o) => self.operand(o, span)?.1,
            Rvalue::Load(p) => self.place(p, span)?.1,
            Rvalue::Len(p) => self.length(p, span)?.0,
            Rvalue::Unary { op, arg } => {
                let (ty, a) = self.operand(arg, span)?;
                match op {
                    UnOp::Not => format!("!({a})"),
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
                } else {
                    let int = self.int_ty(&left_ty, span)?;
                    self.operation(stmt, integer::binary(*op, int, &a, &b))?
                }
            }
            Rvalue::Cast { arg, to, wrapping } => {
                let (from, a) = self.operand(arg, span)?;
                let int = self.int_ty(&from, span)?;
                self.operation(stmt, integer::cast(int, *to, *wrapping, &a))?
            }
            Rvalue::Struct { fields, .. } | Rvalue::Array(fields) => {
                let fields = fields
                    .iter()
                    .map(|o| self.operand(o, span).map(|(_, s)| s))
                    .collect::<GenResult<Vec<_>>>()?;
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
                    self.out
                        .begin(&format!("for (size_t i = 0; i < {len}; ++i)"));
                    self.out.line(format!("{target}.data[i] = {a};"));
                    self.out.end();
                    return Ok(());
                }
                // Core already evaluated the element, including for an empty repeat.
                format!("({name}){{0}}")
            }
            Rvalue::Some(payload) => format!(
                "({name}){{ .tag = 1, .value = {} }}",
                self.operand(payload, span)?.1
            ),
            Rvalue::None => format!("({name}){{0}}"),
            Rvalue::Variant { index, .. } => format!("({name}){{ .tag = UINT32_C({index}) }}"),
        };
        self.out.line(format!("{target} = {value};"));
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
        self.out.line(format!(
            "(void)fwrite({}, 1, {}, stderr);",
            c_bytes(message.as_bytes()),
            message.len()
        ));
        self.out.line(format!("exit({status});"));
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
                    Pattern::Some(_) => format!("({value}).tag"),
                    Pattern::None => format!("!({value}).tag"),
                    Pattern::Variant(n) => format!("({value}).tag == UINT32_C({n})"),
                    Pattern::Bool(b) => format!("({value}) == {}", u8::from(*b)),
                    Pattern::Int(decimal) => {
                        let int = self.int_ty(&ty, span)?;
                        let bits = integer::literal(int, decimal)
                            .ok_or_else(|| bad_core(span, "invalid integer pattern"))?;
                        format!("({value}) == {bits}")
                    }
                    Pattern::Wildcard => {
                        return Err(bad_core(span, "wildcard before final switch arm"))
                    }
                };
                let keyword = if i > 0 { "else if" } else { "if" };
                format!("{keyword} ({test})")
            };
            self.out.begin(&prefix);
            if let Pattern::Some(Some(id)) = arm.pattern {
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
        let f = self
            .program
            .fns
            .get(id.index())
            .ok_or_else(|| bad_core(span, "unknown callee"))?;
        if f.intrinsic == Some(Intrinsic::ReadByte) {
            self.out.begin("");
            self.out.line("int byte = fgetc(stdin);");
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
            self.out.line(format!("{lhs}mk_{}({});", op.name(), actual.join(", ")));
            return Ok(());
        }
        if let Some(intrinsic) = f.intrinsic {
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
        } else if let Some(id) = dst {
            let (_, target) = self.slot(id, span)?;
            self.out.line(format!("{target} = {call}"));
        } else {
            self.out.line(format!("(void){call}"));
        }
        if has_scratch {
            for index in scratch {
                self.out.line(format!("free(scratch{index});"));
            }
            self.out.end();
        }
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
            (
                Intrinsic::PrintInt | Intrinsic::PrintUint | Intrinsic::PrintBool,
                [Arg::Value(o)],
            ) => {
                let (_, value) = self.operand(o, span)?;
                match op {
                    Intrinsic::PrintInt => {
                        *self.decimal = true;
                        format!("mk_decimal(mk_i_magnitude({value}, 64, mk_i_negative({value}, 64, 1)), mk_i_negative({value}, 64, 1));")
                    }
                    Intrinsic::PrintUint => {
                        *self.decimal = true;
                        format!("mk_decimal({value}, 0);")
                    }
                    _ => format!(
                        "(void)fwrite(({value}) ? {} : {}, 1, ({value}) ? 4 : 5, stdout);",
                        c_bytes(b"true"),
                        c_bytes(b"false")
                    ),
                }
            }
            _ => return Err(bad_core(span, "invalid console intrinsic arguments")),
        };
        self.out.line(text);
        Ok(())
    }
}
