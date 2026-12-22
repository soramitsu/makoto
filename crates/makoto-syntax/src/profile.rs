//! The language profiles at the syntax level.
//!
//! The parser accepts the 0.2 services profile (ch. 01 §8). Two things here relate it to the
//! profiles around it:
//!
//! * [`refusal`] — the message of a construct that 0.2 still excludes (ch. 01 §8 intro,
//!   ch. 09 §1): `not supported in 0.2: <feature>`, under the code the construct had in 0.1
//!   (`E0201`–`E0229`) or one of the 0.2 exclusion codes (`E0230`–`E0249`);
//! * [`constructs_beyond_0_1`] — every construct of a successfully parsed file that 0.1 did
//!   not have, as diagnostics under the codes 0.1 refused them with. A checker that knows only
//!   the 0.1 language (the front end until it learns the 0.2 constructs) uses it to refuse
//!   such a file cleanly instead of meeting tree nodes it cannot check.

use crate::ast::*;
use crate::codes::{self, Unsupported};
use makoto_base::{Diagnostic, Span};

/// The message of a construct that the 0.2 profile excludes: `not supported in 0.2:
/// <feature>`. Where 0.2 lifts part of a 0.1 exclusion, the feature names the part that
/// remains (`isize` of the wide integers, `impl Trait` types of the traits).
pub fn refusal(u: Unsupported) -> String {
    let feature = match u {
        Unsupported::WideIntegers => "`isize`",
        Unsupported::Traits => "`impl Trait` types",
        _ => u.feature(),
    };
    format!("not supported in 0.2: {feature}")
}

/// The built-in type names that may begin a path in 0.2 (`u64::cmp`, `Option::map`); none is
/// an identifier, so a 0.1 path never begins with one.
const BUILTIN_TYPE_PREFIXES: [&str; 13] =
    ["u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "bool", "Option"];

/// The effects of 0.2 beyond `io` (ch. 01 §8.13); 0.1 refused them as future effects.
const NEW_EFFECTS: [&str; 7] = ["alloc", "fs", "net", "time", "rand", "env", "thread"];

/// Every construct of `file` that is not part of the 0.1 language, in source order, as an
/// error with the code and message 0.1 gave it (ch. 01 §6.2, ch. 05 §11.7). Constructs that
/// 0.1 had no refusal code for are reported as unexpected tokens (`E0100`), patterns as bad
/// patterns (`E0121`) and attributes as bad attributes (`E0117`). The members of a trait or
/// impl are not inspected: the item itself is reported.
///
/// `file` must have parsed without errors; on a partial tree the result is incomplete.
pub fn constructs_beyond_0_1(file: &File) -> Vec<Diagnostic> {
    let mut g = Gate { out: Vec::new() };
    for item in &file.items {
        g.item(item);
    }
    g.out.sort_by(|a, b| (a.span.lo, a.span.hi).cmp(&(b.span.lo, b.span.hi)));
    g.out
}

struct Gate {
    out: Vec<Diagnostic>,
}

impl Gate {
    fn unsupported(&mut self, u: Unsupported, span: Span) {
        self.out.push(Diagnostic::error(u.code(), span, u.message()));
    }

    fn other(&mut self, code: &'static str, span: Span, what: &str) {
        self.out.push(Diagnostic::error(code, span, format!("not supported in 0.1: {what}")));
    }

    fn item(&mut self, item: &Item) {
        self.attrs(item);
        match &item.kind {
            ItemKind::Trait(_) => return self.unsupported(Unsupported::Traits, item.span),
            ItemKind::Impl(_) => return self.unsupported(Unsupported::Methods, item.span),
            ItemKind::Fn(f) => {
                if let Some(s) = f.constant {
                    self.other(codes::UNEXPECTED_TOKEN, s, "constant functions");
                }
                if let Some(s) = f.partial {
                    self.unsupported(Unsupported::PartialFn, s);
                }
                self.generics(&f.generics);
                self.self_param(&f.self_param);
                self.params(&f.params);
                if let Some(t) = &f.ret {
                    self.ty(t);
                }
                self.clauses(&f.clauses);
                if let Some(b) = &f.body {
                    self.block(b);
                }
            }
            ItemKind::SpecFn(f) => {
                self.generics(&f.generics);
                self.self_param(&f.self_param);
                self.params(&f.params);
                self.ty(&f.ret);
                self.clauses(&f.clauses);
                match &f.body {
                    Some(b) => self.expr(&b.expr),
                    None => self.other(
                        codes::UNEXPECTED_TOKEN,
                        f.name.span,
                        "spec functions without a body",
                    ),
                }
            }
            ItemKind::Lemma(l) => {
                self.generics(&l.generics);
                self.self_param(&l.self_param);
                self.params(&l.params);
                self.clauses(&l.clauses);
                if let Some(b) = &l.body {
                    self.proof_block(b);
                }
            }
            ItemKind::Axiom(a) => {
                self.generics(&a.generics);
                self.params(&a.params);
                self.clauses(&a.clauses);
            }
            ItemKind::Struct(s) => {
                self.generics(&s.generics);
                for f in &s.fields {
                    self.ty(&f.ty);
                }
                if let Some(ts) = &s.tuple {
                    self.unsupported(Unsupported::Tuples, item.span);
                    for t in ts {
                        self.ty(t);
                    }
                }
                if let Some(inv) = &s.invariant {
                    self.other(codes::UNEXPECTED_TOKEN, inv.span, "struct invariants");
                    self.expr(&inv.pred.expr);
                }
            }
            ItemKind::Enum(e) => {
                self.generics(&e.generics);
                for v in &e.variants {
                    match &v.fields {
                        VariantFields::Unit => {}
                        VariantFields::Tuple(ts) => {
                            self.unsupported(Unsupported::EnumPayloads, v.span);
                            ts.iter().for_each(|t| self.ty(t));
                        }
                        VariantFields::Named(fs) => {
                            self.unsupported(Unsupported::EnumPayloads, v.span);
                            fs.iter().for_each(|f| self.ty(&f.ty));
                        }
                    }
                }
            }
            ItemKind::TypeAlias(t) => {
                self.generics(&t.generics);
                self.ty(&t.ty);
                if let Some(r) = &t.refinement {
                    self.expr(&r.expr);
                }
                self.clauses(&t.clauses);
            }
            ItemKind::Const(c) => {
                self.ty(&c.ty);
                if let ExprKind::Str(_) = c.value.kind {
                    self.unsupported(Unsupported::StringValues, c.value.span);
                } else {
                    self.expr(&c.value);
                }
            }
            ItemKind::Example(e) => {
                self.path(&e.callee);
                for a in &e.args {
                    self.expr(&a.before.expr);
                    if let Some(x) = &a.after {
                        self.expr(&x.expr);
                    }
                }
                if let Some(o) = &e.outcome {
                    self.expr(&o.value.expr);
                }
            }
            ItemKind::Use(u) => {
                self.module_prefix(&u.module);
                if let UseNames::Group { span, .. } = &u.names {
                    self.other(codes::UNEXPECTED_TOKEN, *span, "grouped imports");
                }
            }
            ItemKind::Mod(_) => {}
        }
    }

    /// 0.1 knew `#[derive(Copy)]` on structs only, and no `#[linear]`.
    fn attrs(&mut self, item: &Item) {
        for a in &item.attrs {
            match a.name.name.as_str() {
                "derive" if a.args.len() != 1 || a.args[0].name != "Copy" => {
                    self.out.push(Diagnostic::error(
                        codes::BAD_ATTRIBUTE,
                        a.span,
                        "the only derive is `#[derive(Copy)]`",
                    ));
                }
                "derive" if !matches!(item.kind, ItemKind::Struct(_)) => {
                    self.out.push(Diagnostic::error(
                        codes::BAD_ATTRIBUTE,
                        a.span,
                        "`#[derive(Copy)]` applies only to structs",
                    ));
                }
                // Boundary contracts may be declared by a 0.1 dependency of
                // a 0.2 root. Ukehi checks the proof rules of the linked root.
                "linear" | "err_only_on_alloc_failure" | "clear_registers" => self.out.push(Diagnostic::error(
                    codes::BAD_ATTRIBUTE,
                    a.span,
                    format!("unknown attribute `{}`; expected `#[derive(Copy)]`, `#[test]` or `#[inline(always)]`", a.name.name),
                )),
                _ => {}
            }
        }
    }

    fn generics(&mut self, g: &Option<Generics>) {
        if let Some(g) = g {
            self.unsupported(Unsupported::Generics, g.span);
        }
    }

    fn self_param(&mut self, s: &Option<SelfParam>) {
        if let Some(s) = s {
            self.unsupported(Unsupported::Methods, s.span);
        }
    }

    fn params(&mut self, ps: &[Param]) {
        for p in ps {
            self.ty(&p.ty);
        }
    }

    fn clauses(&mut self, cs: &[Clause]) {
        for c in cs {
            match &c.kind {
                ClauseKind::Requires(e) | ClauseKind::Ensures(e) | ClauseKind::Invariant(e) => {
                    self.expr(&e.expr)
                }
                ClauseKind::Decreases(es) => es.iter().for_each(|e| self.expr(&e.expr)),
                ClauseKind::Writes { lo, hi, .. } => {
                    self.other(codes::UNEXPECTED_TOKEN, c.span, "`writes` clauses");
                    self.expr(&lo.expr);
                    self.expr(&hi.expr);
                }
                ClauseKind::Uses(effects) => {
                    for e in effects {
                        if NEW_EFFECTS.contains(&e.name.as_str()) {
                            let msg = format!("not supported in 0.1: effect `{}`", e.name);
                            self.out.push(Diagnostic::error(Unsupported::Effect.code(), e.span, msg));
                        }
                    }
                }
            }
        }
    }

    fn int_type(&mut self, t: IntType, span: Span) {
        if matches!(t, IntType::U128 | IntType::I128) {
            self.unsupported(Unsupported::WideIntegers, span);
        }
    }

    fn int_suffix(&mut self, t: IntSuffix, span: Span) {
        match t {
            IntSuffix::Machine(t) => self.int_type(t, span),
            IntSuffix::BigInt | IntSuffix::BigUint => {
                self.other(Unsupported::WideIntegers.code(), span, "arbitrary-precision integer literals")
            }
        }
    }

    fn module_prefix(&mut self, prefix: &Ident) {
        if prefix.name.starts_with("std::") {
            self.unsupported(Unsupported::NestedModules, prefix.span);
        }
    }

    fn path(&mut self, p: &Path) {
        if let Some(prefix) = &p.prefix {
            self.module_prefix(prefix);
            // `Self::f` and `u64::cmp`: associated functions of a type.
            if prefix.name == "Self" || BUILTIN_TYPE_PREFIXES.contains(&prefix.name.as_str()) {
                self.unsupported(Unsupported::Methods, prefix.span);
            }
        }
    }

    fn ty(&mut self, t: &Type) {
        match &t.kind {
            TypeKind::Bool | TypeKind::Unit | TypeKind::MathInt | TypeKind::Nat => {}
            TypeKind::Int(i) => self.int_type(*i, t.span),
            TypeKind::Array { elem, len } => {
                self.ty(elem);
                self.expr(len);
            }
            TypeKind::Ref { referent: x, .. }
            | TypeKind::SliceRef { elem: x, .. }
            | TypeKind::Option(x)
            | TypeKind::Seq(x) => self.ty(x),
            TypeKind::Path(p) => self.path(p),
            TypeKind::Tuple(xs) => {
                self.unsupported(Unsupported::Tuples, t.span);
                xs.iter().for_each(|x| self.ty(x));
            }
            TypeKind::Instance { path, args } => {
                self.path(path);
                let u = match (path.prefix.is_none(), path.name.name.as_str()) {
                    (true, "Result") => Unsupported::ResultType,
                    (true, "Box" | "Vec" | "String") => Unsupported::HeapAllocation,
                    _ => Unsupported::Generics,
                };
                self.unsupported(u, args.span);
                self.generic_args(args);
            }
            TypeKind::Fn(f) => {
                self.unsupported(Unsupported::Closures, t.span);
                if let Some(s) = f.partial {
                    self.unsupported(Unsupported::PartialFn, s);
                }
                f.params.iter().for_each(|p| self.ty(&p.ty));
                if let Some(r) = &f.ret {
                    self.ty(r);
                }
            }
            TypeKind::SelfType => self.unsupported(Unsupported::Methods, t.span),
            TypeKind::Str => self.unsupported(Unsupported::StringValues, t.span),
        }
    }

    fn generic_args(&mut self, a: &GenericArgs) {
        for x in &a.args {
            match x {
                GenericArg::Type(t) => self.ty(t),
                GenericArg::Const(e) => self.expr(e),
            }
        }
    }

    fn block(&mut self, b: &Block) {
        for s in &b.stmts {
            self.stmt(s);
        }
        if let Some(t) = &b.tail {
            self.expr(t);
        }
    }

    fn label(&mut self, l: &Option<Label>) {
        if let Some(l) = l {
            self.unsupported(Unsupported::Lifetimes, l.span);
        }
    }

    fn stmt(&mut self, s: &Stmt) {
        match &s.kind {
            StmtKind::Let(l) => {
                if let Some(t) = &l.ty {
                    self.ty(t);
                }
                self.expr(&l.init);
            }
            StmtKind::GhostLet(l) => {
                if let Some(t) = &l.ty {
                    self.ty(t);
                }
                self.expr(&l.init.expr);
            }
            StmtKind::Assign(a) => {
                self.expr(&a.place);
                self.expr(&a.value);
            }
            StmtKind::Expr(e) => self.expr(&e.expr),
            StmtKind::While(w) => {
                self.label(&w.label);
                if let Some(p) = &w.let_pattern {
                    self.other(codes::UNEXPECTED_TOKEN, p.span, "`while let`");
                    self.pattern(p);
                }
                self.expr(&w.cond);
                self.clauses(&w.clauses);
                self.block(&w.body);
            }
            StmtKind::Return(e) => {
                if let Some(e) = e {
                    self.expr(e);
                }
            }
            StmtKind::Assert(a) => self.assert(a),
            StmtKind::Assume(e) => self.expr(&e.expr),
            StmtKind::Proof(p) => self.proof_block(p),
            StmtKind::Loop(l) => {
                self.unsupported(Unsupported::LoopLoops, s.span);
                self.label(&l.label);
                self.clauses(&l.clauses);
                self.block(&l.body);
            }
            StmtKind::For(f) => {
                self.unsupported(Unsupported::ForLoops, s.span);
                self.label(&f.label);
                match &f.iter {
                    ForIter::Range { lo, hi, .. } => {
                        self.expr(lo);
                        self.expr(hi);
                    }
                    ForIter::Borrow { place, .. } => self.borrowed(place),
                    ForIter::Expr(e) => self.expr(e),
                }
                self.clauses(&f.clauses);
                self.block(&f.body);
            }
            StmtKind::Break(_) => self.unsupported(Unsupported::Break, s.span),
            StmtKind::Continue(_) => self.unsupported(Unsupported::Continue, s.span),
            StmtKind::LetPattern(l) => {
                // A pattern of a 0.1 kind is reported here; the others where they occur.
                if matches!(
                    l.pattern.kind,
                    PatternKind::Wildcard
                        | PatternKind::OptionSome(SomeBinding::Name(_) | SomeBinding::Wildcard(_))
                        | PatternKind::OptionNone
                        | PatternKind::Variant { .. }
                        | PatternKind::Int { .. }
                        | PatternKind::Bool(_)
                ) {
                    self.other(codes::BAD_PATTERN, l.pattern.span, "destructuring `let`");
                }
                self.pattern(&l.pattern);
                if let Some(t) = &l.ty {
                    self.ty(t);
                }
                self.expr(&l.init);
                if let Some(b) = &l.else_block {
                    self.other(codes::UNEXPECTED_TOKEN, b.span, "`let … else`");
                    self.block(b);
                }
            }
        }
    }

    fn assert(&mut self, a: &AssertStmt) {
        self.expr(&a.expr.expr);
        match a.hint.as_ref().map(|h| &h.kind) {
            Some(HintKind::Block(p)) => self.proof_block(p),
            Some(HintKind::Unfold(paths)) => paths.iter().for_each(|p| self.path(p)),
            _ => {}
        }
    }

    fn proof_block(&mut self, p: &ProofBlock) {
        for s in &p.steps {
            match &s.kind {
                ProofStepKind::Assert(a) => self.assert(a),
                ProofStepKind::Assume(e) => self.expr(&e.expr),
                ProofStepKind::Let(l) => {
                    if let Some(t) = &l.ty {
                        self.ty(t);
                    }
                    self.expr(&l.init.expr);
                }
                ProofStepKind::Call(c) => {
                    self.path(&c.callee);
                    c.args.iter().for_each(|a| self.expr(&a.expr));
                }
                ProofStepKind::If(i) => self.proof_if(i),
                ProofStepKind::Match(m) => {
                    self.expr(&m.scrutinee.expr);
                    for arm in &m.arms {
                        self.pattern(&arm.pattern);
                        self.proof_block(&arm.body);
                    }
                }
            }
        }
    }

    fn proof_if(&mut self, i: &ProofIf) {
        self.expr(&i.cond.expr);
        self.proof_block(&i.then_block);
        match &i.else_branch {
            Some(ProofElse::If(x)) => self.proof_if(x),
            Some(ProofElse::Block(b)) => self.proof_block(b),
            None => {}
        }
    }

    /// The operand of a borrow: 0.1 borrowed only a variable followed by field selections.
    fn borrowed(&mut self, e: &Expr) {
        fn element(e: &Expr) -> bool {
            match &e.kind {
                ExprKind::Index { .. } | ExprKind::Subslice { .. } => true,
                ExprKind::Field { base, .. } | ExprKind::TupleField { base, .. } => element(base),
                _ => false,
            }
        }
        if element(e) {
            self.unsupported(Unsupported::ElementBorrows, e.span);
        }
        self.expr(e);
    }

    fn args(&mut self, callee: Option<&Path>, args: &[Arg]) {
        let print_str = callee.is_some_and(|p| p.prefix.is_none() && p.name.name == "print_str");
        for a in args {
            match &a.expr.kind {
                ExprKind::Str(_) if print_str => {}
                ExprKind::Str(_) => self.unsupported(Unsupported::StringValues, a.expr.span),
                _ if a.borrow.is_some() => self.borrowed(&a.expr),
                _ => self.expr(&a.expr),
            }
        }
    }

    fn expr(&mut self, e: &Expr) {
        match &e.kind {
            ExprKind::Int(l) => {
                if let Some(t) = l.suffix {
                    self.int_suffix(t, e.span);
                }
            }
            ExprKind::Bool(_)
            | ExprKind::ByteString(_)
            | ExprKind::Unit
            | ExprKind::OptionNone
            | ExprKind::Unreachable
            | ExprKind::Result
            | ExprKind::SelfValue
            | ExprKind::SeqEmpty => {}
            ExprKind::IntBound { ty, .. } => self.int_type(*ty, e.span),
            ExprKind::Str(_) => self.unsupported(Unsupported::StringValues, e.span),
            ExprKind::Path(p) => self.path(p),
            ExprKind::Call(c) => {
                self.path(&c.callee);
                if let Some(g) = &c.generics {
                    self.unsupported(Unsupported::Generics, g.span);
                    self.generic_args(g);
                }
                self.args(Some(&c.callee), &c.args);
            }
            ExprKind::Paren(x)
            | ExprKind::OptionSome(x)
            | ExprKind::Old(x)
            | ExprKind::Len(x) => self.expr(x),
            ExprKind::Array(xs) => xs.iter().for_each(|x| self.expr(x)),
            ExprKind::Repeat { elem, len } => {
                self.expr(elem);
                self.expr(len);
            }
            ExprKind::StructLit(s) => {
                self.path(&s.path);
                s.fields.iter().for_each(|f| self.expr(&f.value));
                if let Some(b) = &s.base {
                    self.other(codes::UNEXPECTED_TOKEN, b.span, "struct update syntax `..base`");
                    self.expr(b);
                }
            }
            ExprKind::If(i) => self.if_expr(i),
            ExprKind::Match(m) => {
                self.expr(&m.scrutinee);
                for arm in &m.arms {
                    self.pattern(&arm.pattern);
                    self.expr(&arm.body);
                }
            }
            ExprKind::Block(b) => self.block(b),
            ExprKind::Field { base, .. } => self.expr(base),
            ExprKind::Index { base, index } => {
                self.expr(base);
                self.expr(index);
            }
            ExprKind::SeqUpdate { base, index: a, value: b }
            | ExprKind::SeqSubrange { base, lo: a, hi: b } => {
                self.expr(base);
                self.expr(a);
                self.expr(b);
            }
            ExprKind::SeqPush { base, value: x } | ExprKind::SeqConcat { base, other: x } => {
                self.expr(base);
                self.expr(x);
            }
            ExprKind::Unary { operand, .. } => self.expr(operand),
            ExprKind::Binary { lhs, rhs, .. } => {
                self.expr(lhs);
                self.expr(rhs);
            }
            ExprKind::Chain { first, rest } => {
                self.expr(first);
                rest.iter().for_each(|l| self.expr(&l.operand));
            }
            ExprKind::Cast { expr, ty, .. } => {
                self.expr(expr);
                self.ty(ty);
            }
            ExprKind::Quant(q) => {
                for b in &q.binders {
                    match &b.kind {
                        BinderKind::Typed(t) => self.ty(t),
                        BinderKind::Range { lo, hi } => {
                            self.expr(lo);
                            self.expr(hi);
                        }
                    }
                }
                self.expr(&q.body);
            }
            ExprKind::Tuple(xs) => {
                self.unsupported(Unsupported::Tuples, e.span);
                xs.iter().for_each(|x| self.expr(x));
            }
            ExprKind::TupleField { base, index_span, .. } => {
                self.unsupported(Unsupported::Tuples, *index_span);
                self.expr(base);
            }
            ExprKind::MethodCall(m) => {
                self.expr(&m.receiver);
                self.unsupported(Unsupported::Methods, m.method.span);
                if let Some(g) = &m.generics {
                    self.generic_args(g);
                }
                self.args(None, &m.args);
            }
            ExprKind::Try(x) => {
                self.expr(x);
                self.other(codes::UNEXPECTED_TOKEN, Span { lo: e.span.hi - 1, ..e.span }, "the `?` operator");
            }
            ExprKind::Closure(c) => {
                self.unsupported(Unsupported::Closures, e.span);
                c.params.iter().filter_map(|p| p.ty.as_ref()).for_each(|t| self.ty(t));
                if let Some(t) = &c.ret {
                    self.ty(t);
                }
                self.clauses(&c.clauses);
                self.expr(&c.body);
            }
            ExprKind::Deref(x) => {
                self.out.push(Diagnostic::error(
                    codes::UNEXPECTED_TOKEN,
                    e.span,
                    "there is no dereference operator in 0.1; reference parameters are accessed \
                     transparently",
                ));
                self.expr(x);
            }
            ExprKind::View(x) => {
                self.expr(x);
                self.other(codes::UNEXPECTED_TOKEN, Span { lo: e.span.hi - 1, ..e.span }, "views `e@`");
            }
            ExprKind::Subslice { base, lo, hi } => {
                self.expr(base);
                if let Some(x) = lo {
                    self.expr(x);
                }
                if let Some(x) = hi {
                    self.expr(x);
                }
            }
        }
    }

    fn if_expr(&mut self, i: &IfExpr) {
        if let Some(p) = &i.let_pattern {
            self.other(codes::UNEXPECTED_TOKEN, p.span, "`if let`");
            self.pattern(p);
        }
        self.expr(&i.cond);
        self.block(&i.then_block);
        match &i.else_branch {
            Some(Else::If(x)) => self.if_expr(x),
            Some(Else::Block(b)) => self.block(b),
            None => {}
        }
    }

    fn pattern(&mut self, p: &Pattern) {
        match &p.kind {
            PatternKind::Wildcard
            | PatternKind::OptionNone
            | PatternKind::Bool(_) => {}
            PatternKind::Variant { enum_name, .. } => self.module_prefix(enum_name),
            PatternKind::OptionSome(SomeBinding::Name(_) | SomeBinding::Wildcard(_)) => {}
            PatternKind::Int { lit, .. } => {
                if let Some(t) = lit.suffix {
                    self.int_suffix(t, p.span);
                }
            }
            // A pattern beyond 0.1 is reported once, at its outermost node.
            PatternKind::OptionSome(SomeBinding::Pattern(x)) => {
                self.other(codes::BAD_PATTERN, x.span, "nested patterns")
            }
            PatternKind::Binding { .. } => self.other(codes::BAD_PATTERN, p.span, "binding patterns"),
            PatternKind::TupleStruct { .. } | PatternKind::Struct { .. } => {
                self.unsupported(Unsupported::EnumPayloads, p.span)
            }
            PatternKind::Tuple(_) => self.unsupported(Unsupported::Tuples, p.span),
            PatternKind::Or(_) => self.other(codes::BAD_PATTERN, p.span, "or-patterns"),
            PatternKind::Range { .. } => self.other(codes::BAD_PATTERN, p.span, "range patterns"),
        }
    }
}
