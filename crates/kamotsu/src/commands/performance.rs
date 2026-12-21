//! Optional build diagnostics. Static Core sites and native compiler observations
//! are separate. Neither is a timing result or an input to certification.
use super::Ctx;
use crate::compiler::VerifiedPackage;
use crate::package::Package;
use crate::report::Format;
use makoto_base::Digest;
use makoto_cgen::{recipe::CompilerRemarks, Mode};
use makoto_core::{Arg, Block, Func, Operand, Program, Rvalue, StmtKind, Ty};
use serde::Serialize;
use std::collections::BTreeMap;
use std::fmt::Write;
use std::path::Path;

#[derive(Serialize)]
struct CopySite {
    location: String,
    operation: &'static str,
    bytes: u64,
}

#[derive(Serialize)]
struct Function {
    name: String,
    location: String,
    symbol: String,
    inline_requested: bool,
    unroll_requests: usize,
    array_copies: Vec<CopySite>,
}

impl Function {
    fn scan(&mut self, pkg: &Package, func: &Func, block: &Block) {
        for stmt in block {
            let mut copy = |operation, id: makoto_core::LocalId| {
                let Ty::Array(element, n) = &func.locals[id.index()].ty else {
                    return;
                };
                let width = match element.base(pkg.program()) {
                    Ty::Bool => 1,
                    Ty::Int(int) => int.bits() / 8,
                    _ => return,
                };
                self.array_copies.push(CopySite {
                    location: pkg.map.location(stmt.span),
                    operation,
                    bytes: u64::from(*n) * u64::from(width),
                });
            };
            match &stmt.kind {
                StmtKind::Let {
                    dst,
                    rv: Rvalue::Use(Operand::Copy(_)) | Rvalue::Load(_),
                } => copy("read", *dst),
                StmtKind::Assign {
                    src: Operand::Copy(id), ..
                } => copy("assignment", *id),
                StmtKind::Call { args, .. } => {
                    for arg in args {
                        if let Arg::Value(Operand::Copy(id)) = arg {
                            copy("by-value argument", *id);
                        }
                    }
                }
                StmtKind::Return {
                    value: Some(Operand::Copy(id)),
                } => copy("return", *id),
                StmtKind::If {
                    then_block, else_block, ..
                } => {
                    self.scan(pkg, func, then_block);
                    self.scan(pkg, func, else_block);
                }
                StmtKind::While { head, body, unroll, .. } => {
                    self.unroll_requests += usize::from(*unroll);
                    self.scan(pkg, func, head);
                    self.scan(pkg, func, body);
                }
                StmtKind::Switch { arms, .. } => {
                    for arm in arms {
                        self.scan(pkg, func, &arm.body);
                    }
                }
                _ => {}
            }
        }
    }
}

#[derive(Serialize)]
struct Frame {
    function: String,
    symbol: String,
    bytes: u64,
    storage: String,
}

// Resolve only known generated symbols. In particular, a missing symbol is
// never counted as evidence of inlining: dead functions also disappear.
fn source_name(program: &Program, symbol: &str) -> Option<String> {
    if matches!(symbol, "mk_entry" | "main") {
        let entry = &program.fns.get(program.entry?.index())?.name;
        return Some(format!("{entry} [{symbol} wrapper]"));
    }
    for (prefix, suffix) in [
        ("mk_fn", ""),
        ("mk_task_entry", " [task entry]"),
        ("mk_project_fn", " [projection]"),
        ("mk_reuse_fn", " [reuse]"),
    ] {
        if let Some(i) = symbol.strip_prefix(prefix) {
            let function = program.fns.get(i.parse::<usize>().ok()?)?;
            return Some(format!("{}{suffix}", function.name));
        }
    }
    None
}

#[derive(Default, Serialize)]
struct Observations {
    frames: Vec<Frame>,
    // Callee -> caller -> number of reported inline events
    inlined_into: BTreeMap<String, BTreeMap<String, usize>>,
    optimizations: BTreeMap<String, BTreeMap<String, usize>>,
}

impl Observations {
    fn read(program: &Program, remarks: &CompilerRemarks) -> Self {
        let mut result = Self::default();
        for line in remarks.stack_usage.lines() {
            let mut fields = line.split('\t');
            let Some(symbol) = fields.next().and_then(|s| s.rsplit(':').next()) else {
                continue;
            };
            let Some(function) = source_name(program, symbol) else {
                continue;
            };
            let Some(bytes) = fields.next().and_then(|s| s.parse().ok()) else {
                continue;
            };
            let Some(storage) = fields.next() else { continue };
            result.frames.push(Frame {
                function,
                symbol: symbol.to_owned(),
                bytes,
                storage: storage.to_owned(),
            });
        }
        result.frames.sort_by_key(|frame| std::cmp::Reverse(frame.bytes));

        // Read only the plain identifiers in Clang's optimization records.
        // Ignore unfamiliar layouts, missed passes and estimates.
        for block in remarks.optimizations.split("\n...") {
            let block = block.trim_start();
            if !block.starts_with("--- !Passed\n") {
                continue;
            }
            let field = |key| {
                block
                    .lines()
                    .find_map(|line| line.trim_start().strip_prefix(key).map(str::trim))
            };
            let Some(function) = field("Function:").and_then(|s| source_name(program, s)) else {
                continue;
            };
            match (field("Pass:"), field("Name:")) {
                (Some("inline"), Some("Inlined" | "AlwaysInline")) => {
                    if let Some(callee) = field("- Callee:").and_then(|s| source_name(program, s)) {
                        *result
                            .inlined_into
                            .entry(callee)
                            .or_default()
                            .entry(function)
                            .or_default() += 1;
                    }
                }
                (Some("loop-vectorize" | "loop-unroll" | "slp-vectorizer"), Some(name)) => {
                    *result
                        .optimizations
                        .entry(function)
                        .or_default()
                        .entry(name.to_owned())
                        .or_default() += 1;
                }
                _ => {}
            }
        }
        result
    }
}

#[derive(Serialize)]
struct Report<'a> {
    package: &'a str,
    mode: &'static str,
    functions: Vec<Function>,
    compiler: Option<Observations>,
    compiler_status: String,
}

impl Report<'_> {
    fn human(&self) -> String {
        let mut out = format!("Build performance for {} ({})\n", self.package, self.mode);
        out.push_str("Source hints and potential array copies before optimization. Sizes describe one visit to each site. The optimizer can remove copies.\n");
        for f in &self.functions {
            if !f.inline_requested && f.unroll_requests == 0 && f.array_copies.is_empty() {
                continue;
            }
            let _ = writeln!(out, "  {}  {}  ({})", f.name, f.location, f.symbol);
            if f.inline_requested {
                out.push_str("    inline(always) requested for release\n");
            }
            if f.unroll_requests != 0 {
                let _ = writeln!(out, "    {} loop unroll request(s) for release", f.unroll_requests);
            }
            for site in &f.array_copies {
                let _ = writeln!(out, "    {} bytes, {} at {}", site.bytes, site.operation, site.location);
            }
        }
        let _ = writeln!(out, "{}", self.compiler_status);
        if let Some(compiler) = &self.compiler {
            out.push_str("Stack frames in bytes, largest first (one frame per symbol, excluding callees)\n");
            for f in &compiler.frames {
                let _ = writeln!(out, "  {:>8}  {}  {} ({})", f.bytes, f.storage, f.function, f.symbol);
            }
            out.push_str("Compiler decisions (reported sites)\n");
            for (callee, callers) in &compiler.inlined_into {
                for (caller, n) in callers {
                    let _ = writeln!(out, "  {callee} inlined into {caller} ({n})");
                }
            }
            for (function, passes) in &compiler.optimizations {
                for (name, n) in passes {
                    let _ = writeln!(out, "  {function}  {name} ({n})");
                }
            }
        }
        out
    }
}

pub(crate) fn report(ctx: &Ctx, verified: &VerifiedPackage<'_>, mode: Mode, binary: Option<(Digest, &Path)>) {
    let pkg = verified.package();
    let program = verified.program();
    let mut functions = Vec::new();
    for (i, f) in program.fns.iter().enumerate() {
        let Some(body) = &f.body else { continue };
        // Library analysis uses a synthetic main that has no source counterpart.
        if f.test || (binary.is_none() && program.entry.is_some_and(|id| id.index() == i)) {
            continue;
        }
        let mut item = Function {
            name: f.name.to_string(),
            location: pkg.map.location(f.span),
            symbol: format!("mk_fn{i}"),
            inline_requested: f.inline_always,
            unroll_requests: 0,
            array_copies: Vec::new(),
        };
        item.scan(pkg, f, body);
        functions.push(item);
    }
    let (compiler, compiler_status) = if let Some((expected, work)) = binary {
        let observed = crate::native::recipe().and_then(|recipe| {
            makoto_cgen::recipe::performance_remarks(
                program,
                &crate::compiler::runtime_of(pkg),
                mode,
                &recipe,
                expected,
                work,
            )
        });
        match observed {
            Ok(Some(remarks)) => (
                Some(Observations::read(program, &remarks)),
                "Apple Clang diagnostics from a separate compile of the same generated C.".into(),
            ),
            Ok(None) => (
                None,
                "This target has no native reporting support. Showing Core sites only.".into(),
            ),
            Err(error) => (
                None,
                format!("Native report unavailable. {}", error.render(&pkg.map).trim()),
            ),
        }
    } else {
        (
            None,
            "This source library gets native code when an executable uses it.".into(),
        )
    };

    let report = Report {
        package: pkg.name(),
        mode: if mode == Mode::Release { "release" } else { "checked" },
        functions,
        compiler,
        compiler_status,
    };
    match ctx.reporter.format() {
        Format::Human => ctx.reporter.text(report.human()),
        Format::Json => ctx.reporter.record("performance", serde_json::json!(report)),
    }
}
