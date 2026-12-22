//! A stable, human-readable rendering of Core (`makotoc emit-core --pretty`, diagnostics).
//!
//! The rendering is deterministic: it depends only on the [`Program`] value. It never panics,
//! also not on ill-formed Core (an out-of-range index renders as `?kind#N`), so that the
//! validator can use it in its own messages.
//!
//! Conventions:
//! - a local renders as `name#id` (`name'k#id` for the `k`-th shadowing binding, `%tN#id` for
//!   the `N`-th temporary); a bound variable as `name$id`;
//! - machine integer constants carry their type suffix (`7u32`), mathematical integers are
//!   bare (`7`), `nat` literals end in `nat`;
//! - every statement starts with its site, `sN:`; nested blocks are indented by two spaces;
//! - specification binary operators are fully parenthesised.

use makoto_core::*;
use std::fmt::Write;

/// The whole program.
pub fn pretty(p: &Program) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "package {}", p.package);
    for (i, f) in p.files.iter().enumerate() {
        let _ = writeln!(out, "file {i} {f}");
    }
    match p.entry {
        Some(e) => {
            let _ = writeln!(out, "entry {} (fn #{})", fn_name(p, e), e.0);
        }
        None => out.push_str("entry none\n"),
    }
    for (i, t) in p.types.iter().enumerate() {
        out.push('\n');
        let _ = write!(out, "type #{i} ");
        match t {
            TypeDef::Struct(s) => {
                let _ = write!(
                    out,
                    "struct {}{}{}{} {{",
                    s.name,
                    if s.copy { " copy" } else { "" },
                    if s.linear { " linear" } else { "" },
                    type_origin(s.origin)
                );
                for (k, fd) in s.fields.iter().enumerate() {
                    let _ = write!(out, "{} {}: {}", if k == 0 { "" } else { "," }, fd.name, ty(p, &fd.ty));
                }
                out.push_str(if s.fields.is_empty() { "}\n" } else { " }\n" });
            }
            TypeDef::Enum(e) => {
                // A fieldless variant prints as its bare name, so a 0.1 enum prints as before.
                let vs: Vec<String> = e
                    .variants
                    .iter()
                    .enumerate()
                    .map(|(k, v)| match e.payload(k as u32) {
                        [] => v.clone(),
                        fs => {
                            let fs: Vec<String> = fs.iter().map(|t| ty(p, t)).collect();
                            format!("{v}({})", fs.join(", "))
                        }
                    })
                    .collect();
                let _ = writeln!(out, "enum {}{} {{ {} }}", e.name, type_origin(e.origin), vs.join(", "));
            }
            TypeDef::Refine(r) => {
                let _ = writeln!(
                    out,
                    "refine {} = {} where {}",
                    r.name,
                    ty(p, &r.base),
                    spec(p, &[], &r.pred)
                );
            }
        }
    }
    for c in &p.consts {
        out.push('\n');
        let _ = writeln!(
            out,
            "const {}{}: {} = {}",
            vis(c.public),
            c.name,
            ty(p, &c.ty),
            spec(p, &[], &c.value)
        );
    }
    for (i, f) in p.spec_fns.iter().enumerate() {
        out.push('\n');
        let mut flags = Vec::new();
        if f.recursive {
            flags.push("recursive");
        }
        if f.sealed {
            flags.push("sealed");
        }
        let params: Vec<String> =
            f.params.iter().map(|l| format!("{}: {}", local(&f.locals, *l), local_ty(p, &f.locals, *l))).collect();
        let _ = writeln!(
            out,
            "spec fn #{i} {}{}({}) -> {}{}",
            vis(f.public),
            f.name,
            params.join(", "),
            ty(p, &f.ret),
            if flags.is_empty() { String::new() } else { format!(" [{}]", flags.join(", ")) }
        );
        locals_table(&mut out, p, &f.locals, f.params.len());
        clauses(&mut out, p, &f.locals, "requires", &f.requires);
        measure(&mut out, p, &f.locals, "decreases", &f.decreases);
        let _ = writeln!(out, "  = {}", spec(p, &f.locals, &f.body));
    }
    for (i, l) in p.lemmas.iter().enumerate() {
        out.push('\n');
        let params: Vec<String> =
            l.params.iter().map(|x| format!("{}: {}", local(&l.locals, *x), local_ty(p, &l.locals, *x))).collect();
        let _ = writeln!(
            out,
            "{} #{i} {}{}({})",
            if l.is_axiom() { "axiom" } else { "lemma" },
            vis(l.public),
            l.name,
            params.join(", ")
        );
        locals_table(&mut out, p, &l.locals, l.params.len());
        clauses(&mut out, p, &l.locals, "requires", &l.requires);
        clauses(&mut out, p, &l.locals, "ensures", &l.ensures);
        measure(&mut out, p, &l.locals, "decreases", &l.decreases);
        if let Some(body) = &l.body {
            out.push_str("  {\n");
            for g in body {
                ghost_stmt(&mut out, p, &l.locals, g, 2);
            }
            out.push_str("  }\n");
        }
    }
    for (i, f) in p.fns.iter().enumerate() {
        out.push('\n');
        func(&mut out, p, FnId(i as u32), f);
    }
    for e in &p.examples {
        out.push('\n');
        out.push_str(&example(p, e));
        out.push('\n');
    }
    out
}

/// The ` [origin]` marker of a generated type; empty for a declared one.
fn type_origin(o: Option<TypeOrigin>) -> &'static str {
    match o {
        None => "",
        Some(TypeOrigin::Tuple) => " [tuple]",
        Some(TypeOrigin::Closure) => " [closure]",
        Some(TypeOrigin::FnType) => " [fn type]",
        Some(TypeOrigin::Instance) => " [instance]",
    }
}

fn vis(public: bool) -> &'static str {
    if public {
        "pub "
    } else {
        ""
    }
}

fn func(out: &mut String, p: &Program, id: FnId, f: &Func) {
    let params: Vec<String> = f
        .params
        .iter()
        .map(|pa| {
            let prefix = match pa.mode {
                ParamMode::Value => "",
                ParamMode::Ref => "&",
                ParamMode::RefMut => "&mut ",
                ParamMode::Ghost => "ghost ",
            };
            format!("{prefix}{}: {}", local(&f.locals, pa.local), local_ty(p, &f.locals, pa.local))
        })
        .collect();
    let mut flags = Vec::new();
    if f.test {
        flags.push("test".to_string());
    }
    if f.inline_always {
        flags.push("inline(always)".to_string());
    }
    if f.clear_registers {
        flags.push("clear_registers".to_string());
    }
    if f.partial {
        flags.push("partial".to_string());
    }
    if let Some(i) = f.intrinsic {
        flags.push(format!("intrinsic {i:?}"));
    }
    let _ = writeln!(
        out,
        "fn #{} {}{}({}) -> {}{}",
        id.0,
        vis(f.public),
        f.name,
        params.join(", "),
        ty(p, &f.ret),
        if flags.is_empty() { String::new() } else { format!(" [{}]", flags.join(", ")) }
    );
    if !f.effects.is_empty() {
        let e: Vec<&str> = f.effects.iter().map(|e| e.name()).collect();
        let _ = writeln!(out, "  uses {}", e.join(", "));
    }
    if let Some(t) = &f.trait_contract {
        clauses(out, p, &f.locals, "trait requires", &t.requires);
        clauses(out, p, &f.locals, "trait ensures", &t.ensures);
    }
    clauses(out, p, &f.locals, "requires", &f.requires);
    clauses(out, p, &f.locals, "ensures", &f.ensures);
    measure(out, p, &f.locals, "decreases", &f.decreases);
    locals_table(out, p, &f.locals, f.params.len());
    if let Some(body) = &f.body {
        out.push_str("  {\n");
        block(out, p, &f.locals, body, 2);
        out.push_str("  }\n");
    }
}

fn locals_table(out: &mut String, p: &Program, locals: &[LocalDecl], nparams: usize) {
    if locals.len() <= nparams {
        return;
    }
    out.push_str("  locals\n");
    for (i, d) in locals.iter().enumerate().skip(nparams) {
        let mut flags = String::new();
        if d.ghost {
            flags.push_str(" ghost");
        }
        if d.mutable {
            flags.push_str(" mut");
        }
        let _ = writeln!(out, "    {}: {}{}", local(locals, LocalId(i as u32)), ty(p, &d.ty), flags);
    }
}

fn clauses(out: &mut String, p: &Program, locals: &[LocalDecl], kw: &str, cs: &[Clause]) {
    for c in cs {
        let origin = match c.origin {
            ClauseOrigin::Inline => "",
            ClauseOrigin::SpecFile => " [spec file]",
            ClauseOrigin::Refinement => " [refinement]",
            ClauseOrigin::Intrinsic => " [intrinsic]",
        };
        let _ = writeln!(out, "  {kw}{origin} {}", spec(p, locals, &c.prop));
    }
}

fn measure(out: &mut String, p: &Program, locals: &[LocalDecl], kw: &str, m: &[Spec]) {
    if !m.is_empty() {
        let parts: Vec<String> = m.iter().map(|e| spec(p, locals, e)).collect();
        let _ = writeln!(out, "  {kw} {}", parts.join(", "));
    }
}

fn pad(out: &mut String, depth: usize) {
    for _ in 0..depth {
        out.push_str("  ");
    }
}

fn block(out: &mut String, p: &Program, locals: &[LocalDecl], b: &[Stmt], depth: usize) {
    for s in b {
        stmt(out, p, locals, s, depth);
    }
}

fn stmt(out: &mut String, p: &Program, locals: &[LocalDecl], s: &Stmt, depth: usize) {
    pad(out, depth);
    let _ = write!(out, "s{}: ", s.site.0);
    match &s.kind {
        StmtKind::If { cond, then_block, else_block } => {
            let _ = writeln!(out, "if {} {{", operand(locals, cond));
            block(out, p, locals, then_block, depth + 1);
            pad(out, depth);
            out.push_str("} else {\n");
            block(out, p, locals, else_block, depth + 1);
            pad(out, depth);
            out.push_str("}\n");
        }
        StmtKind::Switch { scrutinee, arms } => {
            let _ = writeln!(out, "switch {} {{", operand(locals, scrutinee));
            for a in arms {
                pad(out, depth + 1);
                let _ = writeln!(out, "{} => {{", pattern(p, locals, &a.pattern));
                block(out, p, locals, &a.body, depth + 2);
                pad(out, depth + 1);
                out.push_str("}\n");
            }
            pad(out, depth);
            out.push_str("}\n");
        }
        StmtKind::While { head, cond, invariants, decreases, body, unroll } => {
            if *unroll { out.push_str("#[unroll] "); }
            out.push_str("while {\n");
            block(out, p, locals, head, depth + 1);
            pad(out, depth);
            let _ = writeln!(out, "}} test {}", operand(locals, cond));
            for c in invariants {
                pad(out, depth + 1);
                let _ = writeln!(out, "invariant {}", spec(p, locals, &c.prop));
            }
            let parts: Vec<String> = decreases.iter().map(|e| spec(p, locals, e)).collect();
            pad(out, depth + 1);
            let _ = writeln!(out, "decreases {}", parts.join(", "));
            pad(out, depth);
            out.push_str("do {\n");
            block(out, p, locals, body, depth + 1);
            pad(out, depth);
            out.push_str("}\n");
        }
        StmtKind::Ghost(k) => ghost_kind(out, p, locals, k, depth),
        StmtKind::Let { .. }
        | StmtKind::BoundsCheck { .. }
        | StmtKind::Assign { .. }
        | StmtKind::Call { .. }
        | StmtKind::Return { .. }
        | StmtKind::Unreachable
        | StmtKind::Break { .. }
        | StmtKind::Continue { .. }
        | StmtKind::VariantCheck { .. }
        | StmtKind::RangeCheck { .. }
        | StmtKind::Drop { .. }
        | StmtKind::Spawn { .. }
        | StmtKind::WithLock { .. } => {
            out.push_str(&stmt_line(p, locals, s));
            out.push('\n');
        }
    }
}

/// A one-line rendering of a statement, without its site and without nested blocks (for
/// diagnostics).
pub fn pretty_stmt(p: &Program, locals: &[LocalDecl], s: &Stmt) -> String {
    format!("s{}: {}", s.site.0, stmt_line(p, locals, s))
}

fn stmt_line(p: &Program, locals: &[LocalDecl], s: &Stmt) -> String {
    match &s.kind {
        StmtKind::Let { dst, rv } => format!("let {} = {}", local(locals, *dst), rvalue(p, locals, rv)),
        StmtKind::BoundsCheck { dst, index, place: pl } => format!(
            "let {} = bounds_check({} < len({}))",
            local(locals, *dst),
            operand(locals, index),
            place(p, locals, pl)
        ),
        StmtKind::Assign { place: pl, src } => {
            format!("{} := {}", place(p, locals, pl), operand(locals, src))
        }
        StmtKind::Call { dst, callee, args, ghost_args } => {
            let Callee::Fn(f) = callee;
            let mut parts: Vec<String> = args.iter().map(|a| arg(p, locals, a)).collect();
            for g in ghost_args {
                parts.push(format!("ghost {}", spec(p, locals, g)));
            }
            let call = format!("call {}({})", fn_name(p, *f), parts.join(", "));
            match dst {
                Some(d) => format!("let {} = {call}", local(locals, *d)),
                None => call,
            }
        }
        StmtKind::If { cond, .. } => format!("if {} {{ … }} else {{ … }}", operand(locals, cond)),
        StmtKind::Switch { scrutinee, .. } => format!("switch {} {{ … }}", operand(locals, scrutinee)),
        StmtKind::While { cond, .. } => format!("while {{ … }} test {} do {{ … }}", operand(locals, cond)),
        StmtKind::Return { value } => match value {
            Some(v) => format!("return {}", operand(locals, v)),
            None => "return".to_string(),
        },
        StmtKind::Unreachable => "unreachable".to_string(),
        StmtKind::Ghost(k) => format!("ghost {}", ghost_line(p, locals, k)),
        StmtKind::Break { depth } => format!("break {depth}"),
        StmtKind::Continue { depth } => format!("continue {depth}"),
        StmtKind::VariantCheck { place: pl, variant } => {
            let shown = match place_ty(p, locals, pl) {
                Some(t) => variant_label(p, &t, *variant),
                None => format!("variant {variant}"),
            };
            format!("variant_check({} is {shown})", place(p, locals, pl))
        }
        StmtKind::RangeCheck { place: pl, lo, hi, lo_dst, hi_dst } => format!(
            "let ({}, {}) = range_check({} <= {} <= len({}))",
            local(locals, *lo_dst),
            local(locals, *hi_dst),
            operand(locals, lo),
            operand(locals, hi),
            place(p, locals, pl)
        ),
        StmtKind::Drop { place: pl } => format!("drop {}", place(p, locals, pl)),
        StmtKind::Spawn { dst, callee, args } => {
            let parts: Vec<String> = args.iter().map(|a| operand(locals, a)).collect();
            format!("let {} = spawn {}({})", local(locals, *dst), fn_name(p, *callee), parts.join(", "))
        }
        StmtKind::WithLock { dst, mutex, callee, args } => {
            let mut parts = vec![format!("&mut lock {}", place(p, locals, mutex))];
            parts.extend(args.iter().map(|a| arg(p, locals, a)));
            let call = format!("with_lock {}({})", fn_name(p, *callee), parts.join(", "));
            match dst {
                Some(d) => format!("let {} = {call}", local(locals, *d)),
                None => call,
            }
        }
    }
}

fn ghost_stmt(out: &mut String, p: &Program, locals: &[LocalDecl], g: &GhostStmt, depth: usize) {
    pad(out, depth);
    let _ = write!(out, "s{}: ", g.site.0);
    ghost_kind(out, p, locals, &g.kind, depth);
}

/// Writes the rest of the line after `sN: ` and any nested steps.
fn ghost_kind(out: &mut String, p: &Program, locals: &[LocalDecl], k: &GhostKind, depth: usize) {
    let steps_block = |out: &mut String, steps: &[GhostStmt], depth: usize| {
        for g in steps {
            ghost_stmt(out, p, locals, g, depth);
        }
    };
    match k {
        GhostKind::AssertBy { prop, steps } => {
            let _ = writeln!(out, "ghost assert {} by {{", spec(p, locals, prop));
            steps_block(out, steps, depth + 1);
            pad(out, depth);
            out.push_str("}\n");
        }
        GhostKind::AssertForall { binders, guard, prop, steps } => {
            let g = match guard {
                Some(g) => format!("{} ==> ", spec(p, locals, g)),
                None => String::new(),
            };
            let _ = writeln!(
                out,
                "ghost assert forall |{}| {g}{} by {{",
                binder_list(p, locals, binders),
                spec(p, locals, prop)
            );
            steps_block(out, steps, depth + 1);
            pad(out, depth);
            out.push_str("}\n");
        }
        GhostKind::If { cond, then_steps, else_steps } => {
            let _ = writeln!(out, "ghost if {} {{", spec(p, locals, cond));
            steps_block(out, then_steps, depth + 1);
            pad(out, depth);
            out.push_str("} else {\n");
            steps_block(out, else_steps, depth + 1);
            pad(out, depth);
            out.push_str("}\n");
        }
        GhostKind::Match { scrutinee, arms } => {
            let _ = writeln!(out, "ghost match {} {{", spec(p, locals, scrutinee));
            for a in arms {
                pad(out, depth + 1);
                let _ = writeln!(out, "{} => {{", spec_pattern(p, locals, &a.pattern));
                steps_block(out, &a.steps, depth + 2);
                pad(out, depth + 1);
                out.push_str("}\n");
            }
            pad(out, depth);
            out.push_str("}\n");
        }
        _ => {
            let _ = writeln!(out, "ghost {}", ghost_line(p, locals, k));
        }
    }
}

fn ghost_line(p: &Program, locals: &[LocalDecl], k: &GhostKind) -> String {
    match k {
        GhostKind::Assert { prop, hint } => {
            let h = match hint {
                Hint::Auto => String::new(),
                Hint::Arith => " by arith".into(),
                Hint::Bits => " by bits".into(),
                Hint::Compute => " by compute".into(),
                Hint::Unfold(fs) => {
                    let names: Vec<String> = fs.iter().map(|f| spec_fn_name(p, *f)).collect();
                    format!(" by unfold({})", names.join(", "))
                }
            };
            format!("assert {}{h}", spec(p, locals, prop))
        }
        GhostKind::AssertBy { prop, .. } => format!("assert {} by {{ … }}", spec(p, locals, prop)),
        GhostKind::AssertForall { binders, prop, .. } => {
            format!("assert forall |{}| {} by {{ … }}", binder_list(p, locals, binders), spec(p, locals, prop))
        }
        GhostKind::Assume { prop } => format!("assume {}", spec(p, locals, prop)),
        GhostKind::Let { dst, value } => format!("let {} = {}", local(locals, *dst), spec(p, locals, value)),
        GhostKind::LemmaCall { lemma, args } => {
            let parts: Vec<String> = args.iter().map(|a| spec(p, locals, a)).collect();
            let name = match p.lemmas.get(lemma.index()) {
                Some(l) => l.name.to_string(),
                None => format!("?lemma#{}", lemma.0),
            };
            format!("{name}({})", parts.join(", "))
        }
        GhostKind::If { cond, .. } => format!("if {} {{ … }} else {{ … }}", spec(p, locals, cond)),
        GhostKind::Match { scrutinee, .. } => format!("match {} {{ … }}", spec(p, locals, scrutinee)),
    }
}

fn example(p: &Program, e: &Example) -> String {
    let callee = match p.fns.get(e.callee.index()) {
        Some(f) => f.name.to_string(),
        None => format!("?fn#{}", e.callee.0),
    };
    let args: Vec<String> = e
        .args
        .iter()
        .map(|a| match &a.after {
            Some(after) => format!("{} => {}", spec(p, &[], &a.before), spec(p, &[], after)),
            None => spec(p, &[], &a.before),
        })
        .collect();
    let rel = if e.positive { "==" } else { "!=" };
    let outcome = match &e.outcome {
        Some(o) => format!(" {rel} {}", spec(p, &[], o)),
        None if e.positive => String::new(),
        None => " != ()".to_string(),
    };
    format!("example {}: {callee}({}){outcome}", e.name, args.join(", "))
}

// ---------------------------------------------------------------------------------------------
// Leaves

/// A type, with full item names; never panics.
pub fn ty(p: &Program, t: &Ty) -> String {
    match t {
        Ty::Unit => "()".into(),
        Ty::Bool => "bool".into(),
        Ty::Int(i) => i.name().into(),
        Ty::Array(e, n) => format!("[{}; {n}]", ty(p, e)),
        Ty::Slice(e) => format!("[{}]", ty(p, e)),
        Ty::Option(e) => format!("Option<{}>", ty(p, e)),
        Ty::Struct(id) | Ty::Enum(id) | Ty::Refined(id) => match p.types.get(id.index()) {
            Some(d) => d.name().to_string(),
            None => format!("?type#{}", id.0),
        },
        Ty::MathInt => "int".into(),
        Ty::MathNat => "nat".into(),
        Ty::BigInt => "BigInt".into(),
        Ty::BigUint => "BigUint".into(),
        Ty::Seq(e) => format!("Seq<{}>", ty(p, e)),
        Ty::Box(e) => format!("Box<{}>", ty(p, e)),
        Ty::Vec(e) => format!("Vec<{}>", ty(p, e)),
        Ty::Shared(e) => format!("Shared<{}>", ty(p, e)),
        Ty::Mutex(e) => format!("Mutex<{}>", ty(p, e)),
        Ty::Atomic(e) => format!("Atomic<{}>", ty(p, e)),
        Ty::Task(e) => format!("Task<{}>", ty(p, e)),
        Ty::MathMap(k, v) => format!("Map<{}, {}>", ty(p, k), ty(p, v)),
        Ty::MathSet(e) => format!("Set<{}>", ty(p, e)),
    }
}

/// A local's name as rendered everywhere (`name#id`, `name'k#id`, `%tN#id`).
pub fn local(locals: &[LocalDecl], l: LocalId) -> String {
    local_label(locals, l).to_string()
}

pub(crate) fn local_label(locals: &[LocalDecl], l: LocalId) -> impl std::fmt::Display + '_ {
    std::fmt::from_fn(move |f| match locals.get(l.index()).map(|d| &d.origin) {
        Some(LocalOrigin::Source { name, shadow: 0 }) => write!(f, "{name}#{}", l.0),
        Some(LocalOrigin::Source { name, shadow }) => write!(f, "{name}'{shadow}#{}", l.0),
        Some(LocalOrigin::Temp(n)) => write!(f, "%t{n}#{}", l.0),
        None => write!(f, "?local#{}", l.0),
    })
}

fn local_ty(p: &Program, locals: &[LocalDecl], l: LocalId) -> String {
    match locals.get(l.index()) {
        Some(d) => ty(p, &d.ty),
        None => "?".into(),
    }
}

/// A function's qualified name, or `?fn#N`.
pub fn fn_name(p: &Program, f: FnId) -> String {
    match p.fns.get(f.index()) {
        Some(func) => func.name.to_string(),
        None => format!("?fn#{}", f.0),
    }
}

fn spec_fn_name(p: &Program, f: SpecFnId) -> String {
    match p.spec_fns.get(f.index()) {
        Some(s) => s.name.to_string(),
        None => format!("?spec_fn#{}", f.0),
    }
}

/// An executable operand.
pub fn operand(locals: &[LocalDecl], o: &Operand) -> String {
    match o {
        Operand::Copy(l) => local(locals, *l),
        Operand::Move(l) => format!("move {}", local(locals, *l)),
        Operand::Const(c) => const_val(c),
    }
}

fn const_val(c: &ConstVal) -> String {
    match c {
        ConstVal::Unit => "()".into(),
        ConstVal::Bool(b) => b.to_string(),
        ConstVal::BigInt { value, unsigned } => format!("{value}{}", if *unsigned { "BigUint" } else { "BigInt" }),
        ConstVal::Int { value, ty } => format!("{value}{ty}"),
        ConstVal::Bytes(bytes) => {
            let mut s = String::from("b\"");
            for b in bytes {
                match *b {
                    b'"' => s.push_str("\\\""),
                    b'\\' => s.push_str("\\\\"),
                    b'\n' => s.push_str("\\n"),
                    b'\r' => s.push_str("\\r"),
                    b'\t' => s.push_str("\\t"),
                    0x20..=0x7e => s.push(*b as char),
                    other => {
                        let _ = write!(s, "\\x{other:02x}");
                    }
                }
            }
            s.push('"');
            s
        }
    }
}

/// `t` without refinements.
fn strip<'t>(p: &'t Program, t: &'t Ty) -> &'t Ty {
    let mut t = t;
    for _ in 0..=p.types.len() {
        match t {
            Ty::Refined(id) => match p.types.get(id.index()) {
                Some(TypeDef::Refine(r)) => t = &r.base,
                _ => return t,
            },
            _ => return t,
        }
    }
    t
}

fn field_name(p: &Program, struct_ty: &Ty, i: u32) -> String {
    if let Ty::Struct(id) = strip(p, struct_ty) {
        if let Some(TypeDef::Struct(s)) = p.types.get(id.index()) {
            if let Some(f) = s.fields.get(i as usize) {
                return f.name.clone();
            }
        }
    }
    i.to_string()
}

fn field_ty(p: &Program, struct_ty: &Ty, i: u32) -> Option<Ty> {
    if let Ty::Struct(id) = strip(p, struct_ty) {
        if let Some(TypeDef::Struct(s)) = p.types.get(id.index()) {
            return s.fields.get(i as usize).map(|f| f.ty.clone());
        }
    }
    None
}

/// The payload field types of variant `k` of an enum or `Option` type.
fn payload_tys(p: &Program, t: &Ty, k: u32) -> Option<Vec<Ty>> {
    match strip(p, t) {
        Ty::Option(x) => match k {
            0 => Some(Vec::new()),
            1 => Some(vec![(**x).clone()]),
            _ => None,
        },
        Ty::Enum(id) => match p.types.get(id.index()) {
            Some(TypeDef::Enum(e)) if (k as usize) < e.variants.len() => Some(e.payload(k).to_vec()),
            _ => None,
        },
        _ => None,
    }
}

/// The name of variant `k` of an enum (`E::V`) or `Option` (`None`, `Some`) type.
fn variant_label(p: &Program, t: &Ty, k: u32) -> String {
    match strip(p, t) {
        Ty::Option(_) => match k {
            0 => "None".into(),
            1 => "Some".into(),
            _ => format!("Option::?{k}"),
        },
        Ty::Enum(id) => variant_name(p, *id, k),
        _ => format!("variant {k}"),
    }
}

/// The short name of variant `k` (`V`, `None`, `Some`), for a projection.
fn variant_short(p: &Program, t: &Ty, k: u32) -> String {
    match strip(p, t) {
        Ty::Enum(id) => match p.types.get(id.index()) {
            Some(TypeDef::Enum(e)) => e.variants.get(k as usize).cloned().unwrap_or_else(|| format!("?{k}")),
            _ => format!("?{k}"),
        },
        other => variant_label(p, other, k),
    }
}

/// What a place prefix denotes while it is rendered: a value of a type, or the payload record
/// of one variant after `Proj::Variant`.
enum Cur {
    Ty(Ty),
    Payload(Vec<Ty>),
    Unknown,
}

fn place_cur(p: &Program, locals: &[LocalDecl], pl: &Place, mut out: Option<&mut String>) -> Cur {
    let mut cur = match locals.get(pl.local.index()) {
        Some(d) => Cur::Ty(d.ty.clone()),
        None => Cur::Unknown,
    };
    for pr in &pl.proj {
        cur = match (pr, cur) {
            (Proj::Field(i), Cur::Payload(fs)) => {
                if let Some(s) = out.as_deref_mut() {
                    let _ = write!(s, ".{i}");
                }
                fs.get(*i as usize).cloned().map_or(Cur::Unknown, Cur::Ty)
            }
            (Proj::Field(i), cur) => {
                let t = match cur {
                    Cur::Ty(t) => t,
                    _ => Ty::Unit,
                };
                if let Some(s) = out.as_deref_mut() {
                    let _ = write!(s, ".{}", field_name(p, &t, *i));
                }
                field_ty(p, &t, *i).map_or(Cur::Unknown, Cur::Ty)
            }
            (Proj::Index(l), cur) => {
                if let Some(s) = out.as_deref_mut() {
                    let _ = write!(s, "[{}]", local(locals, *l));
                }
                match cur {
                    Cur::Ty(t) => match strip(p, &t) {
                        Ty::Array(e, _) | Ty::Slice(e) | Ty::Vec(e) => Cur::Ty((**e).clone()),
                        _ => Cur::Unknown,
                    },
                    _ => Cur::Unknown,
                }
            }
            (Proj::Deref, cur) => {
                if let Some(s) = out.as_deref_mut() {
                    s.push_str(".*");
                }
                match cur {
                    Cur::Ty(t) => match strip(p, &t) {
                        Ty::Box(x) | Ty::Shared(x) => Cur::Ty((**x).clone()),
                        _ => Cur::Unknown,
                    },
                    _ => Cur::Unknown,
                }
            }
            (Proj::Variant(k), cur) => match cur {
                Cur::Ty(t) => {
                    if let Some(s) = out.as_deref_mut() {
                        let _ = write!(s, ".<{}>", variant_short(p, &t, *k));
                    }
                    payload_tys(p, &t, *k).map_or(Cur::Unknown, Cur::Payload)
                }
                _ => {
                    if let Some(s) = out.as_deref_mut() {
                        let _ = write!(s, ".<?{k}>");
                    }
                    Cur::Unknown
                }
            },
            (Proj::Range(lo, hi), cur) => {
                if let Some(s) = out.as_deref_mut() {
                    let _ = write!(s, "[{}..{}]", local(locals, *lo), local(locals, *hi));
                }
                match cur {
                    Cur::Ty(t) => match strip(p, &t) {
                        Ty::Array(e, _) | Ty::Slice(e) | Ty::Vec(e) => Cur::Ty(Ty::Slice(e.clone())),
                        _ => Cur::Unknown,
                    },
                    _ => Cur::Unknown,
                }
            }
        };
    }
    cur
}

/// The type of a place, where the printer can resolve it.
fn place_ty(p: &Program, locals: &[LocalDecl], pl: &Place) -> Option<Ty> {
    match place_cur(p, locals, pl, None) {
        Cur::Ty(t) => Some(t),
        _ => None,
    }
}

/// A place, with field and variant names where they can be resolved: `x.f`, `a[i]`,
/// [0.2] `b.*` (through a `Box` or `Shared`), `e.<V>.0` (payload field 0 of variant `V`),
/// `v[lo..hi]`.
pub fn place(p: &Program, locals: &[LocalDecl], pl: &Place) -> String {
    let mut s = local(locals, pl.local);
    place_cur(p, locals, pl, Some(&mut s));
    s
}

fn arg(p: &Program, locals: &[LocalDecl], a: &Arg) -> String {
    match a {
        Arg::Scratch(n) => format!("&mut scratch_bytes({n})"),
        Arg::Value(o) => operand(locals, o),
        Arg::Shared(pl) => format!("&{}", place(p, locals, pl)),
        Arg::Mut(pl) => format!("&mut {}", place(p, locals, pl)),
        Arg::Const(n) => format!("&const {}", const_name(p, *n)),
    }
}

fn binop(op: BinOp) -> &'static str {
    match op {
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::Mul => "*",
        BinOp::AddWrap => "+%",
        BinOp::SubWrap => "-%",
        BinOp::MulWrap => "*%",
        BinOp::Div => "/",
        BinOp::Rem => "%",
        BinOp::Shl => "<<",
        BinOp::ShlWrap => "<<%",
        BinOp::Shr => ">>",
        BinOp::BitAnd => "&",
        BinOp::BitOr => "|",
        BinOp::BitXor => "^",
        BinOp::Eq => "==",
        BinOp::Ne => "!=",
        BinOp::Lt => "<",
        BinOp::Le => "<=",
        BinOp::Gt => ">",
        BinOp::Ge => ">=",
    }
}

/// The name of package constant `n` (`&const` arguments).
fn const_name(p: &Program, n: u32) -> String {
    match p.consts.get(n as usize) {
        Some(c) => c.name.to_string(),
        None => format!("?const#{n}"),
    }
}

fn type_name(p: &Program, id: TypeId) -> String {
    match p.types.get(id.index()) {
        Some(d) => d.name().to_string(),
        None => format!("?type#{}", id.0),
    }
}

fn variant_name(p: &Program, id: TypeId, index: u32) -> String {
    match p.types.get(id.index()) {
        Some(TypeDef::Enum(e)) => match e.variants.get(index as usize) {
            Some(v) => format!("{}::{v}", e.name),
            None => format!("{}::?{index}", e.name),
        },
        _ => format!("{}::?{index}", type_name(p, id)),
    }
}

/// An rvalue.
pub fn rvalue(p: &Program, locals: &[LocalDecl], rv: &Rvalue) -> String {
    let op = |o: &Operand| operand(locals, o);
    match rv {
        Rvalue::Use(o) => op(o),
        Rvalue::Coerce(o) => format!("coerce({})", op(o)),
        Rvalue::Unary { op: u, arg } => match u {
            UnOp::Neg => format!("-{}", op(arg)),
            UnOp::Not => format!("!{}", op(arg)),
            UnOp::BitNot => format!("~{}", op(arg)),
        },
        Rvalue::Binary { op: b, lhs, rhs } => format!("{} {} {}", op(lhs), binop(*b), op(rhs)),
        Rvalue::Cast { arg, to, wrapping } => {
            format!("{} {} {to}", op(arg), if *wrapping { "as%" } else { "as" })
        }
        Rvalue::Load(pl) => format!("load {}", place(p, locals, pl)),
        Rvalue::Len(pl) => format!("len({})", place(p, locals, pl)),
        Rvalue::Struct { ty: t, fields } => {
            let parts: Vec<String> = fields.iter().map(op).collect();
            format!("{} {{ {} }}", type_name(p, *t), parts.join(", "))
        }
        Rvalue::Array(xs) => {
            let parts: Vec<String> = xs.iter().map(op).collect();
            format!("[{}]", parts.join(", "))
        }
        Rvalue::Repeat { elem, len } => format!("[{}; {len}]", op(elem)),
        Rvalue::Some(o) => format!("Some({})", op(o)),
        Rvalue::None => "None".into(),
        Rvalue::Variant { ty: t, index, fields } if fields.is_empty() => variant_name(p, *t, *index),
        Rvalue::Variant { ty: t, index, fields } => {
            let parts: Vec<String> = fields.iter().map(op).collect();
            format!("{}({})", variant_name(p, *t, *index), parts.join(", "))
        }
        Rvalue::Tag(pl) => format!("tag({})", place(p, locals, pl)),
        Rvalue::Unbox(o) => format!("unbox({})", op(o)),
        Rvalue::Unpack(o) => format!("unpack({})", op(o)),
    }
}

fn pattern(p: &Program, locals: &[LocalDecl], pat: &Pattern) -> String {
    let _ = p;
    match pat {
        Pattern::Some(Some(l)) => format!("Some({})", local(locals, *l)),
        Pattern::Some(None) => "Some(_)".into(),
        Pattern::None => "None".into(),
        Pattern::Variant(i) => format!("variant {i}"),
        Pattern::Int(s) => s.clone(),
        Pattern::Bool(b) => b.to_string(),
        Pattern::Wildcard => "_".into(),
        Pattern::Bind { variant, binds } => {
            let parts: Vec<String> = binds.iter().map(|b| b.map_or("_".into(), |l| local(locals, l))).collect();
            format!("variant {variant}({})", parts.join(", "))
        }
    }
}

fn spec_pattern(p: &Program, locals: &[LocalDecl], pat: &SpecPattern) -> String {
    match pat {
        SpecPattern::Some(Some(b)) => format!("Some({})", binder(p, locals, b)),
        SpecPattern::Some(None) => "Some(_)".into(),
        SpecPattern::None => "None".into(),
        SpecPattern::Variant(i) => format!("variant {i}"),
        SpecPattern::Int(s) => s.clone(),
        SpecPattern::Bool(b) => b.to_string(),
        SpecPattern::Wildcard => "_".into(),
        SpecPattern::Bind { variant, binders } => {
            let parts: Vec<String> = binders.iter().map(|b| b.as_ref().map_or("_".into(), |b| binder(p, locals, b))).collect();
            format!("variant {variant}({})", parts.join(", "))
        }
    }
}

fn binder(p: &Program, locals: &[LocalDecl], b: &Binder) -> String {
    match &b.range {
        Some(r) => format!("{}${} in {}..{}", b.name, b.id.0, spec(p, locals, &r.0), spec(p, locals, &r.1)),
        None => format!("{}${}: {}", b.name, b.id.0, ty(p, &b.ty)),
    }
}

fn binder_list(p: &Program, locals: &[LocalDecl], bs: &[Binder]) -> String {
    let parts: Vec<String> = bs.iter().map(|b| binder(p, locals, b)).collect();
    parts.join(", ")
}

fn spec_binop(op: SpecBinOp) -> &'static str {
    match op {
        SpecBinOp::Add => "+",
        SpecBinOp::Sub => "-",
        SpecBinOp::Mul => "*",
        SpecBinOp::Div => "/",
        SpecBinOp::Mod => "%",
        SpecBinOp::Eq => "==",
        SpecBinOp::Ne => "!=",
        SpecBinOp::Lt => "<",
        SpecBinOp::Le => "<=",
        SpecBinOp::Gt => ">",
        SpecBinOp::Ge => ">=",
        SpecBinOp::And => "&&",
        SpecBinOp::Or => "||",
        SpecBinOp::Implies => "==>",
        SpecBinOp::Iff => "<==>",
    }
}

fn machine_op(op: MachineOp) -> &'static str {
    match op {
        MachineOp::Cast => "cast",
        MachineOp::CastWrap => "cast_wrap",
        MachineOp::BitAnd => "bitand",
        MachineOp::BitOr => "bitor",
        MachineOp::BitXor => "bitxor",
        MachineOp::BitNot => "bitnot",
        MachineOp::Shl => "shl",
        MachineOp::ShlWrap => "shl_wrap",
        MachineOp::Shr => "shr",
        MachineOp::AddWrap => "add_wrap",
        MachineOp::SubWrap => "sub_wrap",
        MachineOp::MulWrap => "mul_wrap",
    }
}

/// A specification expression. `locals` names the locals of the enclosing item (empty for a
/// closed expression).
pub fn spec(p: &Program, locals: &[LocalDecl], e: &Spec) -> String {
    let mut names = std::collections::BTreeMap::new();
    collect_binder_names(e, &mut names);
    spec_in(p, locals, &names, e)
}

fn collect_binder_names(e: &Spec, names: &mut std::collections::BTreeMap<u32, String>) {
    crate::build::visit_spec(e, &mut |n| {
        let mut add = |b: &Binder| {
            names.entry(b.id.0).or_insert_with(|| b.name.clone());
        };
        match &n.kind {
            SpecKind::Let(b, _, _) => add(b),
            SpecKind::Forall(bs, _) | SpecKind::Exists(bs, _) => bs.iter().for_each(add),
            SpecKind::Match(_, arms) => {
                for a in arms {
                    match &a.pattern {
                        SpecPattern::Some(Some(b)) => add(b),
                        SpecPattern::Bind { binders, .. } => binders.iter().flatten().for_each(&mut add),
                        SpecPattern::Some(None) | SpecPattern::None | SpecPattern::Variant(_) | SpecPattern::Bool(_) | SpecPattern::Int(_) | SpecPattern::Wildcard => {}
                    }
                }
            }
            // No other node binds a name; `visit_spec` reaches the children of every node.
            _ => {}
        }
    });
}

fn spec_in(p: &Program, locals: &[LocalDecl], names: &std::collections::BTreeMap<u32, String>, e: &Spec) -> String {
    let s = |x: &Spec| spec_in(p, locals, names, x);
    let list = |xs: &[Spec]| xs.iter().map(|x| spec_in(p, locals, names, x)).collect::<Vec<_>>().join(", ");
    match &e.kind {
        SpecKind::Local(l) => local(locals, *l),
        SpecKind::Bound(b) => match names.get(&b.0) {
            Some(n) => format!("{n}${}", b.0),
            None => format!("${}", b.0),
        },
        SpecKind::SelfValue => "self".into(),
        SpecKind::Result => "result".into(),
        SpecKind::Old(x) => format!("old({})", s(x)),
        SpecKind::Int(v) => match &e.ty {
            Ty::Int(t) => format!("{v}{t}"),
            Ty::MathNat => format!("{v}nat"),
            _ => v.clone(),
        },
        SpecKind::Bool(b) => b.to_string(),
        SpecKind::Unit => "()".into(),
        SpecKind::IntMin(t) => format!("{t}::MIN"),
        SpecKind::IntMax(t) => format!("{t}::MAX"),
        SpecKind::Lift(x) => format!("int({})", s(x)),
        SpecKind::Coerce(x) => format!("coerce<{}>({})", ty(p, &e.ty), s(x)),
        SpecKind::Not(x) => format!("!{}", s(x)),
        SpecKind::Neg(x) => format!("-{}", s(x)),
        SpecKind::Binary(op, a, b) => format!("({} {} {})", s(a), spec_binop(*op), s(b)),
        SpecKind::Machine(op, t, xs) => format!("{t}::{}({})", machine_op(*op), list(xs)),
        SpecKind::BigBits(op, xs) => format!("{}::{}({})", ty(p, &e.ty), machine_op(*op), list(xs)),
        SpecKind::Field(x, i) => format!("{}.{}", s(x), field_name(p, x.ty.spec_field_base(), *i)),
        SpecKind::View(x) => format!("view({})", s(x)),
        SpecKind::SeqLen(x) => format!("{}.len()", s(x)),
        SpecKind::SeqIndex(x, i) => format!("{}[{}]", s(x), s(i)),
        SpecKind::SeqUpdate(x, i, v) => format!("{}.update({}, {})", s(x), s(i), s(v)),
        SpecKind::SeqSubrange(x, a, b) => format!("{}.subrange({}, {})", s(x), s(a), s(b)),
        SpecKind::SeqPush(x, v) => format!("{}.push({})", s(x), s(v)),
        SpecKind::SeqConcat(x, t) => format!("{}.concat({})", s(x), s(t)),
        SpecKind::SeqEmpty => format!("{}::empty()", ty(p, &e.ty)),
        SpecKind::SeqLit(xs) => format!("seq[{}]", list(xs)),
        SpecKind::Call(f, xs) => format!("{}({})", spec_fn_name(p, *f), list(xs)),
        SpecKind::If(c, a, b) => format!("(if {} {{ {} }} else {{ {} }})", s(c), s(a), s(b)),
        SpecKind::Match(x, arms) => {
            let parts: Vec<String> = arms
                .iter()
                .map(|a| format!("{} => {}", spec_pattern(p, locals, &a.pattern), s(&a.body)))
                .collect();
            format!("(match {} {{ {} }})", s(x), parts.join(", "))
        }
        SpecKind::Let(b, v, body) => {
            format!("(let {} = {}; {})", binder(p, locals, b), s(v), s(body))
        }
        SpecKind::Forall(bs, body) => format!("(forall |{}| {})", binder_list(p, locals, bs), s(body)),
        SpecKind::Exists(bs, body) => format!("(exists |{}| {})", binder_list(p, locals, bs), s(body)),
        SpecKind::Struct(t, xs) => format!("{} {{ {} }}", type_name(p, *t), list(xs)),
        SpecKind::Array(xs) => format!("[{}]", list(xs)),
        SpecKind::Repeat(x, n) => format!("[{}; {n}]", s(x)),
        SpecKind::Some(x) => format!("Some({})", s(x)),
        SpecKind::None => "None".into(),
        SpecKind::Variant(t, i, xs) if xs.is_empty() => variant_name(p, *t, *i),
        SpecKind::Variant(t, i, xs) => format!("{}({})", variant_name(p, *t, *i), list(xs)),
        SpecKind::MapEmpty | SpecKind::SetEmpty => format!("{}::empty()", ty(p, &e.ty)),
        SpecKind::MapInsert(m, k, v) => format!("{}.insert({}, {})", s(m), s(k), s(v)),
        SpecKind::MapRemove(m, k) | SpecKind::SetRemove(m, k) => format!("{}.remove({})", s(m), s(k)),
        SpecKind::MapGet(m, k) => format!("{}.get({})", s(m), s(k)),
        SpecKind::MapDom(m) => format!("{}.dom()", s(m)),
        SpecKind::SetInsert(m, x) => format!("{}.insert({})", s(m), s(x)),
        SpecKind::SetContains(m, x) => format!("{}.contains({})", s(m), s(x)),
        SpecKind::SetLen(m) => format!("{}.len()", s(m)),
        SpecKind::Tag(x) => format!("tag({})", s(x)),
        SpecKind::Capacity(x) => format!("capacity({})", s(x)),
    }
}

#[cfg(test)]
mod tests;
