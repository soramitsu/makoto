//! Harae (祓): the Makoto linter (`kotowari/05-toolchain.md` §9, `kotowari/02-specification.md`
//! §10.4). Untrusted at every stage: a lint never changes what is proved or built.
//!
//! [`lint`] runs the default lints over the validated Core program and, for the syntactic lints,
//! over the token streams of the `.mkt` sources. Every finding is a warning with a stable
//! code; the result is sorted by file, position and code.
//!
//! | Code | Lint |
//! | --- | --- |
//! | `H0001` | a contradictory `requires` — reported only when a proof of the contradiction is found: a clause that is literally `false`, a clause `p && !p`, or two clauses `p` and `!p` (structurally equal up to spans) |
//! | `H0002` | a public executable function without an `ensures` clause (refinement clauses expanded from types do not count) |
//! | `H0003` | a use of `assume` or `axiom` (each is an assumption-ledger entry; every release refuses them) |
//! | `H0004` | an unused variable or parameter (names starting with `_` are exempt) |
//! | `H0005` | a `uses` clause wider than needed: an effect declared but charged by no call |
//! | `H0006` | a public executable function without a positive example, or without a negative example although its outcome carrier is not a singleton |
//! | `H0007` | opt-in: division or remainder in an executable Core body |

use makoto_base::{Diagnostic, FileId, Span};
use makoto_core::*;
use makoto_syntax::lexer::{Kw, TokenKind};
use std::collections::{BTreeSet, HashMap};

pub const CONTRADICTORY_REQUIRES: &str = "H0001";
pub const PUBLIC_WITHOUT_ENSURES: &str = "H0002";
pub const ASSUMPTION: &str = "H0003";
pub const UNUSED: &str = "H0004";
pub const WIDE_USES: &str = "H0005";
pub const MISSING_EXAMPLES: &str = "H0006";
pub const RUNTIME_DIVISION: &str = "H0007";

/// One `.mkt` source, numbered as in the program's source map.
#[derive(Clone, Copy, Debug)]
pub struct Source<'a> {
    pub file: FileId,
    pub text: &'a str,
}

/// Default lints, sorted by file, position and code.
pub fn lint(p: &Program, sources: &[Source]) -> Vec<Diagnostic> {
    lint_with_options(p, sources, false)
}

/// Optionally flag every executable `/` and `%` in the linked program, including
/// operations on constants and in unused functions. This checks Core operators
/// only. It does not establish constant-time execution.
pub fn lint_with_options(p: &Program, sources: &[Source], deny_division: bool) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    for s in sources {
        assumptions(s, &mut out);
    }
    let mut examples_by_fn = vec![(false, false); p.fns.len()];
    for e in &p.examples {
        if let Some((positive, negative)) = examples_by_fn.get_mut(e.callee.index()) {
            if e.positive { *positive = true; } else { *negative = true; }
        }
    }
    let mut outcomes = SingletonOutcomes::new(p);
    for (i, f) in p.fns.iter().enumerate() {
        if f.intrinsic.is_some() {
            continue;
        }
        contradictory(&f.name, &f.requires, f.span, &mut out);
        unused(&f.name, f, &mut out);
        wide_uses(p, f, &mut out);
        if deny_division {
            runtime_division(f, &mut out);
        }
        if f.public && !f.test {
            if !f.ensures.iter().any(|c| c.origin != ClauseOrigin::Refinement) {
                out.push(Diagnostic::warning(PUBLIC_WITHOUT_ENSURES, f.span, format!("public function `{}` has no `ensures` clause", f.name)).with_note("its callers can rely on nothing about its result or its `&mut` referents"));
            }
            examples(f, examples_by_fn[i], &mut outcomes, &mut out);
        }
    }
    for l in &p.lemmas {
        contradictory(&l.name, &l.requires, l.span, &mut out);
    }
    for s in &p.spec_fns {
        contradictory(&s.name, &s.requires, s.span, &mut out);
    }
    out.sort_by(|a, b| (a.span.file, a.span.lo, &a.code, &a.message).cmp(&(b.span.file, b.span.lo, &b.code, &b.message)));
    out.dedup();
    out
}

/// `H0003`, syntactically: every `assume` and `axiom` keyword token.
fn assumptions(s: &Source, out: &mut Vec<Diagnostic>) {
    // Only literal keyword spellings can produce these tokens. Let the
    // lexer distinguish keywords from strings, identifiers and comments.
    if !s.text.contains("assume") && !s.text.contains("axiom") {
        return;
    }
    for t in makoto_syntax::lexer::lex(s.file, s.text).tokens {
        let what = match t.kind {
            TokenKind::Kw(Kw::Assume) => "`assume` statement",
            TokenKind::Kw(Kw::Axiom) => "`axiom` item",
            _ => continue,
        };
        out.push(
            Diagnostic::warning(ASSUMPTION, t.span, format!("{what}: an entry of the assumption ledger"))
                .with_note("`kamotsu prove` accepts it, but every release refuses a non-empty ledger, used or not"),
        );
    }
}

/// Structural equality of specification expressions, ignoring spans.
fn same(a: &Spec, b: &Spec) -> bool {
    matches!((strip(a), strip(b)), (Some(x), Some(y)) if x == y)
}

fn strip(s: &Spec) -> Option<serde_json::Value> {
    let mut v = serde_json::to_value(s).ok()?;
    scrub(&mut v);
    Some(v)
}

fn scrub(v: &mut serde_json::Value) {
    match v {
        serde_json::Value::Object(m) => {
            m.remove("span");
            m.values_mut().for_each(scrub);
        }
        serde_json::Value::Array(a) => a.iter_mut().for_each(scrub),
        _ => {}
    }
}

fn negation_of<'a>(s: &'a Spec) -> Option<&'a Spec> {
    match &s.kind {
        SpecKind::Not(x) => Some(x),
        _ => None,
    }
}

/// `H0001`.
fn contradictory(name: &QName, requires: &[Clause], span: Span, out: &mut Vec<Diagnostic>) {
    let mut report = |at: Span, why: &str| {
        out.push(
            Diagnostic::warning(CONTRADICTORY_REQUIRES, if at.is_dummy() { span } else { at }, format!("the precondition of `{name}` is contradictory: {why}"))
                .with_note("no call can satisfy it, so every postcondition holds vacuously"),
        );
    };
    for c in requires {
        if matches!(c.prop.kind, SpecKind::Bool(false)) {
            report(c.span, "a clause is `false`");
        }
        if let SpecKind::Binary(SpecBinOp::And, a, b) = &c.prop.kind {
            if negation_of(b).is_some_and(|nb| same(nb, a)) || negation_of(a).is_some_and(|na| same(na, b)) {
                report(c.span, "a clause has the form `p && !p`");
            }
        }
    }
    if requires.len() < 2 {
        return;
    }
    // Index the span-free operands of top-level negations only. A match
    // identifies the later clause in each pair, whichever side came first.
    let mut negated = HashMap::new();
    for (i, c) in requires.iter().enumerate() {
        if let Some(inner) = negation_of(&c.prop).and_then(strip) {
            negated.entry(inner).or_insert_with(Vec::new).push(i);
        }
    }
    if negated.is_empty() {
        return;
    }
    let mut conflicts = vec![false; requires.len()];
    for (i, c) in requires.iter().enumerate() {
        if let Some(indices) = strip(&c.prop).and_then(|p| negated.get_mut(&p)) {
            for &j in indices.iter() {
                conflicts[i.max(j)] = true;
            }
            // Every later !p is marked now. For repeated p, only the
            // earliest !p can affect whether we report that p.
            indices.truncate(1);
        }
    }
    for (c, conflict) in requires.iter().zip(conflicts) {
        if conflict {
            report(c.span, "one clause is the negation of another");
        }
    }
}

#[derive(Clone, Copy, Default)]
struct LocalUse {
    read: bool,
    parameter: Option<ParamMode>,
}

fn read(used: &mut [LocalUse], local: LocalId) {
    if let Some(slot) = used.get_mut(local.index()) {
        slot.read = true;
    }
}

/// `H0004`: source locals (parameters included) that are never read anywhere in the function
/// — body, contracts, measures, invariants and ghost code.
fn unused(name: &QName, f: &Func, out: &mut Vec<Diagnostic>) {
    let mut used = vec![LocalUse::default(); f.locals.len()];
    for p in &f.params {
        if let Some(slot) = used.get_mut(p.local.index()) {
            slot.parameter = Some(p.mode);
        }
    }
    for c in f.requires.iter().chain(&f.ensures) {
        spec_uses(&c.prop, &mut used);
    }
    f.decreases.iter().for_each(|m| spec_uses(m, &mut used));
    if let Some(body) = &f.body {
        block_uses(body, &mut used);
    }
    for (l, usage) in f.locals.iter().zip(used) {
        let LocalOrigin::Source { name: n, .. } = &l.origin else { continue };
        if n.starts_with('_') || usage.read {
            continue;
        }
        let what = if usage.parameter.is_some() { "parameter" } else { "variable" };
        out.push(Diagnostic::warning(UNUSED, l.span, format!("unused {what} `{n}` in `{name}`")).with_note(format!("if this is intentional, name it `_{n}`")));
    }
}

fn spec_uses(s: &Spec, used: &mut [LocalUse]) {
    makoto_validate::build::visit_spec(s, &mut |e| {
        if let SpecKind::Local(l) = e.kind {
            read(used, l);
        }
    });
}

fn place_uses(p: &Place, used: &mut [LocalUse]) {
    read(used, p.local);
    for x in &p.proj {
        match x {
            Proj::Index(l) => {
                read(used, *l);
            }
            Proj::Range(lo, hi) => {
                read(used, *lo);
                read(used, *hi);
            }
            Proj::Field(_) | Proj::Deref | Proj::Variant(_) => {}
        }
    }
}

fn operand_uses(o: &Operand, used: &mut [LocalUse]) {
    if let Operand::Copy(l) | Operand::Move(l) = o {
        read(used, *l);
    }
}

fn block_uses(b: &[Stmt], used: &mut [LocalUse]) {
    for s in b {
        match &s.kind {
            StmtKind::Let { rv, .. } => match rv {
                Rvalue::Use(o) | Rvalue::Coerce(o) | Rvalue::Some(o) => operand_uses(o, used),
                Rvalue::Unary { arg, .. } | Rvalue::Cast { arg, .. } => operand_uses(arg, used),
                Rvalue::Binary { lhs, rhs, .. } => {
                    operand_uses(lhs, used);
                    operand_uses(rhs, used);
                }
                Rvalue::Load(p) | Rvalue::Len(p) => place_uses(p, used),
                Rvalue::Struct { fields, .. } => fields.iter().for_each(|o| operand_uses(o, used)),
                Rvalue::Array(xs) => xs.iter().for_each(|o| operand_uses(o, used)),
                Rvalue::Repeat { elem, .. } => operand_uses(elem, used),
                Rvalue::None => {}
                // [0.2] Validated 0.1 Core has none of these; the uses are still exact.
                Rvalue::Variant { fields, .. } => fields.iter().for_each(|o| operand_uses(o, used)),
                Rvalue::Tag(p) => place_uses(p, used),
                Rvalue::Unbox(o) | Rvalue::Unpack(o) => operand_uses(o, used),
            },
            StmtKind::BoundsCheck { index, place, .. } => {
                operand_uses(index, used);
                place_uses(place, used);
            }
            StmtKind::Assign { place, src } => {
                // A projected store keeps the rest of the root. A whole
                // store counts as a use only for a mutable referent.
                if !place.proj.is_empty() {
                    place_uses(place, used);
                } else if let Some(slot) = used.get_mut(place.local.index()) {
                    slot.read |= slot.parameter == Some(ParamMode::RefMut);
                }
                operand_uses(src, used);
            }
            StmtKind::Call { args, ghost_args, .. } => {
                for a in args {
                    match a {
                        Arg::Scratch(_) | Arg::Const(_) => {},
                        Arg::Value(o) => operand_uses(o, used),
                        Arg::Shared(p) | Arg::Mut(p) => place_uses(p, used),
                    }
                }
                ghost_args.iter().for_each(|g| spec_uses(g, used));
            }
            StmtKind::If { cond, then_block, else_block } => {
                operand_uses(cond, used);
                block_uses(then_block, used);
                block_uses(else_block, used);
            }
            StmtKind::Switch { scrutinee, arms } => {
                operand_uses(scrutinee, used);
                arms.iter().for_each(|a| block_uses(&a.body, used));
            }
            StmtKind::While { head, cond, invariants, decreases, body, .. } => {
                block_uses(head, used);
                operand_uses(cond, used);
                invariants.iter().for_each(|c| spec_uses(&c.prop, used));
                decreases.iter().for_each(|m| spec_uses(m, used));
                block_uses(body, used);
            }
            StmtKind::Return { value } => {
                if let Some(o) = value {
                    operand_uses(o, used);
                }
            }
            StmtKind::Unreachable => {}
            StmtKind::Ghost(g) => ghost_uses(g, used),
            // [0.2] Validated 0.1 Core has none of these; the uses are still exact.
            StmtKind::Break { .. } | StmtKind::Continue { .. } => {}
            StmtKind::VariantCheck { place, .. } | StmtKind::Drop { place } => place_uses(place, used),
            StmtKind::RangeCheck { place, lo, hi, .. } => {
                place_uses(place, used);
                operand_uses(lo, used);
                operand_uses(hi, used);
            }
            StmtKind::Spawn { args, .. } => args.iter().for_each(|o| operand_uses(o, used)),
            StmtKind::WithLock { mutex, args, .. } => {
                place_uses(mutex, used);
                for a in args {
                    match a {
                        Arg::Scratch(_) | Arg::Const(_) => {}
                        Arg::Value(o) => operand_uses(o, used),
                        Arg::Shared(p) | Arg::Mut(p) => place_uses(p, used),
                    }
                }
            }
        }
    }
}

fn ghost_uses(g: &GhostKind, used: &mut [LocalUse]) {
    let steps = |s: &[GhostStmt], used: &mut [LocalUse]| s.iter().for_each(|x| ghost_uses(&x.kind, used));
    match g {
        GhostKind::Assert { prop, .. } | GhostKind::Assume { prop } => spec_uses(prop, used),
        GhostKind::AssertBy { prop, steps: st } => {
            spec_uses(prop, used);
            steps(st, used);
        }
        GhostKind::AssertForall { binders, guard, prop, steps: st } => {
            for b in binders {
                if let Some(r) = &b.range {
                    spec_uses(&r.0, used);
                    spec_uses(&r.1, used);
                }
            }
            if let Some(gd) = guard {
                spec_uses(gd, used);
            }
            spec_uses(prop, used);
            steps(st, used);
        }
        GhostKind::Let { value, .. } => spec_uses(value, used),
        GhostKind::LemmaCall { args, .. } => args.iter().for_each(|a| spec_uses(a, used)),
        GhostKind::If { cond, then_steps, else_steps } => {
            spec_uses(cond, used);
            steps(then_steps, used);
            steps(else_steps, used);
        }
        GhostKind::Match { scrutinee, arms } => {
            spec_uses(scrutinee, used);
            arms.iter().for_each(|a| steps(&a.steps, used));
        }
    }
}

fn visit_block(block: &[Stmt], visit: &mut dyn FnMut(&Stmt)) {
    for s in block {
        visit(s);
        match &s.kind {
            StmtKind::If { then_block, else_block, .. } => {
                visit_block(then_block, visit);
                visit_block(else_block, visit);
            }
            StmtKind::Switch { arms, .. } => arms.iter().for_each(|a| visit_block(&a.body, visit)),
            StmtKind::While { head, body, .. } => {
                visit_block(head, visit);
                visit_block(body, visit);
            }
            _ => {}
        }
    }
}

/// `H0007`. Core operands are atomic. All executable arithmetic is bound by a let.
fn runtime_division(f: &Func, out: &mut Vec<Diagnostic>) {
    let Some(body) = &f.body else { return };
    visit_block(body, &mut |s| {
        let StmtKind::Let { rv: Rvalue::Binary { op, .. }, .. } = &s.kind else { return };
        let symbol = match op {
            BinOp::Div => "/",
            BinOp::Rem => "%",
            _ => return,
        };
        out.push(Diagnostic::warning(RUNTIME_DIVISION, s.span, format!("executable `{symbol}` in `{}` is forbidden by --deny-division", f.name))
            .with_note("division and remainder can take different amounts of time for different operands"));
    });
}

/// The effects a function's calls charge: an intrinsic's effects, or a callee's declared
/// effects (ch. 01 §5.2).
pub fn charged(p: &Program, f: &Func) -> BTreeSet<Effect> {
    let mut out = BTreeSet::new();
    if let Some(b) = &f.body {
        visit_block(b, &mut |s| {
            if let StmtKind::Call { callee: Callee::Fn(id), .. } = &s.kind {
                if let Some(c) = p.fns.get(id.index()) {
                    out.extend(c.effects.iter().copied());
                }
            }
        });
    }
    out
}

/// `H0005`.
fn wide_uses(p: &Program, f: &Func, out: &mut Vec<Diagnostic>) {
    if f.effects.is_empty() {
        return;
    }
    let charged = charged(p, f);
    for e in &f.effects {
        if !charged.contains(e) {
            out.push(
                Diagnostic::warning(WIDE_USES, f.span, format!("`{}` declares `uses {}`, but none of its calls has that effect", f.name, e.name()))
                    .with_note("a narrower `uses` clause lets callers and the audit see that it performs no such effect"),
            );
        }
    }
}

/// Whether the outcome carrier of `f` is statically a singleton (ch. 02 §10.2).
pub fn singleton_outcome(p: &Program, f: &Func) -> bool {
    SingletonOutcomes::new(p).check(f)
}

/// `H0006`.
fn examples(f: &Func, (pos, neg): (bool, bool), outcomes: &mut SingletonOutcomes<'_>, out: &mut Vec<Diagnostic>) {
    if !pos {
        out.push(Diagnostic::warning(MISSING_EXAMPLES, f.span, format!("public function `{}` has no positive example", f.name)).with_note("the strict policy requires at least one `example f(…) == …;`"));
    }
    if !neg && !outcomes.check(f) {
        out.push(
            Diagnostic::warning(MISSING_EXAMPLES, f.span, format!("public function `{}` has no negative example", f.name))
                .with_note("the strict policy requires at least one `example f(…) != …;` showing an outcome the contract forbids"),
        );
    }
}

#[cfg(test)]
mod tests;
