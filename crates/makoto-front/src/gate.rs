//! The load gate of the 0.2 services profile (ch. 01 §8).
//!
//! The parser accepts the whole 0.2 grammar. This front end does not check all of it yet, and
//! the front end is trusted: a construct it does not check must never be accepted. So a 0.2
//! package is refused at load, before resolution, for every construct below, each by name and
//! with the code 0.1 refused it with. A front-end lane that implements a feature deletes the
//! feature's entry here and nothing else (plan §2: L3 generics, traits, closures, function
//! types, invariants and derives; L4 heap types, `*e`, `partial`, the new effects and
//! `#[linear]`).
//!
//! Checked by this front end in 0.2 (lane L2): `u128`/`i128`; tuples and tuple structs;
//! enums with payloads; patterns; `Result` with `?`; inherent `impl` blocks and method calls;
//! `for`, `loop`, labelled `break` and `continue`; `let … else`, `if let`, `while let`;
//! element and subslice loans; string and byte-string literal arguments.

use makoto_base::{Diagnostic, Span};
use makoto_syntax::ast::*;
use makoto_syntax::codes::{self as scodes, Unsupported as U};

/// Every construct of `file` that the 0.2 front end does not check yet, as errors in source
/// order. `file` parsed without errors.
pub(crate) fn unchecked_constructs(file: &File) -> Vec<Diagnostic> {
    let mut g = Gate { out: Vec::new() };
    for item in &file.items {
        g.item(item);
    }
    g.out.sort_by(|a, b| (a.span.lo, a.span.hi, &a.code).cmp(&(b.span.lo, b.span.hi, &b.code)));
    g.out
}

struct Gate {
    out: Vec<Diagnostic>,
}

/// Copy is a structural check. Clone and Eq expand to ordinary trait impls.
const CHECKED_DERIVES: [&str; 3] = ["Copy", "Clone", "Eq"];

/// Integer trait members are dispatched through their concrete impls.
const BUILTIN_TYPE_PREFIXES: [&str; 2] = ["bool", "Option"];

impl Gate {
    fn refuse(&mut self, u: U, span: Span) {
        self.out.push(Diagnostic::error(u.code(), span, format!("not yet supported by this 0.2 front end: {}", u.feature())));
    }

    fn refuse_other(&mut self, code: &'static str, span: Span, what: &str) {
        self.out.push(Diagnostic::error(code, span, format!("not yet supported by this 0.2 front end: {what}")));
    }

    fn item(&mut self, item: &Item) {
        for a in &item.attrs {
            match a.name.name.as_str() {
                "derive" => {
                    for x in &a.args {
                        if !CHECKED_DERIVES.contains(&x.name.as_str()) {
                            self.refuse_other(scodes::BAD_ATTRIBUTE, x.span, &format!("`#[derive({})]`", x.name));
                        }
                    }
                }
                _ => {}
            }
        }
        match &item.kind {
            ItemKind::Trait(t) => {
                if t.generics.is_some() || t.bounds.iter().any(|b| !crate::mono::supported_bound(b)) {
                    self.refuse(U::Traits, item.span);
                }
                for member in &t.items {
                    match &member.kind {
                        ItemKind::Fn(f) if f.generics.is_none() => self.item(member),
                        ItemKind::SpecFn(f) if f.generics.is_none() && f.self_param.is_none() && f.body.is_none() && f.clauses.is_empty() => {
                            self.params(&f.params);
                            self.ty(&f.ret);
                        }
                        ItemKind::Lemma(l) if l.generics.is_none() && l.self_param.is_none() && l.body.is_none() => self.item(member),
                        _ => self.refuse(U::Traits, member.span),
                    }
                }
            }
            ItemKind::Impl(i) => {
                if let Some(t) = i.trait_ref.as_ref().filter(|t| t.args.is_some()) {
                    self.refuse(U::Traits, t.span);
                }
                self.generics(&i.generics);
                self.ty(&i.self_ty);
                for m in &i.items {
                    self.item(m);
                }
            }
            ItemKind::Fn(f) => {
                self.callable_generics(&f.generics);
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
                self.callable_generics(&f.generics);
                self.params(&f.params);
                self.ty(&f.ret);
                self.clauses(&f.clauses);
                match &f.body {
                    Some(b) => self.expr(&b.expr),
                    // Uninterpreted spec functions belong to `std::intrinsics` (lanes L4, L6).
                    None => self.refuse_other(scodes::UNEXPECTED_TOKEN, f.name.span, "spec functions without a body"),
                }
            }
            ItemKind::Lemma(l) => {
                self.callable_generics(&l.generics);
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
                // A single concrete `impl` may specialize a record. Its
                // fields then use the same substitution as every mention
                // of that type (mono::records). Other templates fail closed.
                if let Some(g) = &s.generics {
                    if s.invariant.is_some() || !item.attrs.is_empty()
                        || g.params.iter().any(|p| !matches!(&p.kind, GenericParamKind::Type { bounds, .. } if bounds.is_empty()))
                    {
                        self.refuse(U::Generics, g.span);
                    }
                }
                for f in &s.fields {
                    self.ty(&f.ty);
                }
                for t in s.tuple.iter().flatten() {
                    self.ty(t);
                }
                if let Some(inv) = &s.invariant {
                    self.expr(&inv.pred.expr);
                }
            }
            ItemKind::Enum(e) => {
                self.generics(&e.generics);
                for v in &e.variants {
                    match &v.fields {
                        VariantFields::Unit => {}
                        VariantFields::Tuple(ts) => ts.iter().for_each(|t| self.ty(t)),
                        VariantFields::Named(fs) => fs.iter().for_each(|f| self.ty(&f.ty)),
                    }
                }
            }
            ItemKind::TypeAlias(t) => {
                self.generics(&t.generics);
                self.ty(&t.ty);
                if let Some(r) = &t.refinement {
                    self.expr(&r.expr);
                }
                if !t.clauses.is_empty() {
                    self.refuse(U::Closures, t.clauses[0].span);
                }
                self.clauses(&t.clauses);
            }
            ItemKind::Const(c) => {
                self.ty(&c.ty);
                self.expr(&c.value);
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
            ItemKind::Use(_) | ItemKind::Mod(_) => {}
        }
    }

    fn callable_generics(&mut self, g: &Option<Generics>) {
        for param in g.iter().flat_map(|g| &g.params) {
            if let GenericParamKind::Type { bounds, .. } = &param.kind {
                for b in bounds {
                    if !crate::mono::supported_bound(b) {
                        self.refuse(U::Traits, b.span);
                    }
                }
            }
        }
    }

    fn generics(&mut self, g: &Option<Generics>) {
        if let Some(g) = g {
            self.refuse(U::Generics, g.span);
        }
    }

    fn generic_args(&mut self, g: &GenericArgs) {
        for a in &g.args {
            match a {
                GenericArg::Type(t) => self.ty(t),
                GenericArg::Const(e) => self.expr(e),
            }
        }
    }

    /// `u64::cmp`, `Option::map`: a built-in type before `::`.
    fn path(&mut self, p: &Path) {
        if let Some(prefix) = &p.prefix {
            if BUILTIN_TYPE_PREFIXES.contains(&prefix.name.as_str()) {
                self.refuse_other(U::Methods.code(), prefix.span, &format!("associated functions of the built-in type `{}`", prefix.name));
            }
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
                ClauseKind::Requires(e) | ClauseKind::Ensures(e) | ClauseKind::Invariant(e) => self.expr(&e.expr),
                ClauseKind::Decreases(es) => es.iter().for_each(|e| self.expr(&e.expr)),
                // The window clause of `std::intrinsics` (lanes L4, L6).
                ClauseKind::Writes { lo, hi, .. } => {
                    self.refuse_other(scodes::UNEXPECTED_TOKEN, c.span, "`writes` clauses");
                    self.expr(&lo.expr);
                    self.expr(&hi.expr);
                }
                ClauseKind::Uses(es) => {
                    for e in es {
                        if makoto_core::Effect::from_name(&e.name).is_none() {
                            self.refuse_other(U::Effect.code(), e.span, &format!("the effect `{}`", e.name));
                        }
                    }
                }
            }
        }
    }

    fn ty(&mut self, t: &Type) {
        match &t.kind {
            TypeKind::Bool | TypeKind::Int(_) | TypeKind::Unit | TypeKind::MathInt | TypeKind::Nat | TypeKind::Path(_) | TypeKind::SelfType => {}
            TypeKind::Array { elem, len } => {
                self.ty(elem);
                self.expr(len);
            }
            TypeKind::Ref { referent, .. } => self.ty(referent),
            TypeKind::SliceRef { elem, .. } => self.ty(elem),
            TypeKind::Option(e) | TypeKind::Seq(e) => self.ty(e),
            TypeKind::Tuple(ts) => ts.iter().for_each(|x| self.ty(x)),
            TypeKind::Instance { args, .. } => {
                // Resolve builtins and concrete record instances in types.rs.
                self.generic_args(args);
            }
            TypeKind::Fn(f) => {
                self.refuse(U::Closures, t.span);
                for p in &f.params {
                    self.ty(&p.ty);
                }
                if let Some(r) = &f.ret {
                    self.ty(r);
                }
            }
            // `str` is the bytes `[u8]` behind a reference (types.rs); its `utf8` refinement
            // comes with `std` (plan lane L12).
            TypeKind::Str => {}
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

    fn stmt(&mut self, s: &Stmt) {
        match &s.kind {
            StmtKind::Let(l) => {
                if let Some(t) = &l.ty {
                    self.ty(t);
                }
                self.expr(&l.init);
            }
            StmtKind::GhostLet(g) => {
                if let Some(t) = &g.ty {
                    self.ty(t);
                }
                self.expr(&g.init.expr);
            }
            StmtKind::Assign(a) => {
                self.expr(&a.place);
                self.expr(&a.value);
            }
            StmtKind::Expr(x) => self.expr(&x.expr),
            StmtKind::While(w) => {
                if let Some(p) = &w.let_pattern {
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
                self.clauses(&l.clauses);
                self.block(&l.body);
            }
            StmtKind::For(f) => {
                match &f.iter {
                    ForIter::Range { lo, hi, .. } => {
                        self.expr(lo);
                        self.expr(hi);
                    }
                    ForIter::Borrow { place, .. } => self.expr(place),
                    ForIter::Expr(e) => self.expr(e),
                }
                self.clauses(&f.clauses);
                self.block(&f.body);
            }
            StmtKind::Break(_) | StmtKind::Continue(_) => {}
            StmtKind::LetPattern(l) => {
                self.pattern(&l.pattern);
                if let Some(t) = &l.ty {
                    self.ty(t);
                }
                self.expr(&l.init);
                if let Some(b) = &l.else_block {
                    self.block(b);
                }
            }
        }
    }

    fn assert(&mut self, a: &AssertStmt) {
        self.expr(&a.expr.expr);
        if let Some(Hint { kind: HintKind::Block(b), .. }) = &a.hint {
            self.proof_block(b);
        }
    }

    fn proof_block(&mut self, b: &ProofBlock) {
        for s in &b.steps {
            match &s.kind {
                ProofStepKind::Assert(a) => self.assert(a),
                ProofStepKind::Assume(e) => self.expr(&e.expr),
                ProofStepKind::Let(l) => {
                    if let Some(t) = &l.ty {
                        self.ty(t);
                    }
                    self.expr(&l.init.expr);
                }
                ProofStepKind::Call(c) => c.args.iter().for_each(|a| self.expr(&a.expr)),
                ProofStepKind::If(i) => self.proof_if(i),
                ProofStepKind::Match(m) => {
                    self.expr(&m.scrutinee.expr);
                    for a in &m.arms {
                        self.pattern(&a.pattern);
                        self.proof_block(&a.body);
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

    fn pattern(&mut self, p: &Pattern) {
        match &p.kind {
            PatternKind::OptionSome(SomeBinding::Pattern(x)) => self.pattern(x),
            PatternKind::TupleStruct { elems, .. } | PatternKind::Tuple(elems) | PatternKind::Or(elems) => {
                elems.iter().for_each(|x| self.pattern(x))
            }
            PatternKind::Struct { fields, .. } => {
                for f in fields {
                    if let Some(x) = &f.pattern {
                        self.pattern(x);
                    }
                }
            }
            _ => {}
        }
    }

    fn args(&mut self, args: &[Arg]) {
        for a in args {
            self.expr(&a.expr);
        }
    }

    fn if_expr(&mut self, i: &IfExpr) {
        if let Some(p) = &i.let_pattern {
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

    fn expr(&mut self, e: &Expr) {
        match &e.kind {
            ExprKind::Int(_)
            | ExprKind::Bool(_)
            | ExprKind::Str(_)
            | ExprKind::ByteString(_)
            | ExprKind::Unit
            | ExprKind::IntBound { .. }
            | ExprKind::OptionNone
            | ExprKind::Unreachable
            | ExprKind::Result
            | ExprKind::SelfValue
            | ExprKind::SeqEmpty => {}
            ExprKind::Path(p) => self.path(p),
            ExprKind::Call(c) => {
                self.path(&c.callee);
                if let Some(g) = &c.generics {
                    if c.is_scratch_bytes() {
                        self.refuse(U::Generics, g.span);
                    }
                    self.generic_args(g);
                }
                self.args(&c.args);
            }
            ExprKind::MethodCall(m) => {
                self.expr(&m.receiver);
                if let Some(g) = &m.generics {
                    self.refuse(U::Generics, g.span);
                    self.generic_args(g);
                }
                self.args(&m.args);
            }
            ExprKind::Paren(x) | ExprKind::OptionSome(x) | ExprKind::Old(x) | ExprKind::Len(x) | ExprKind::Try(x) => self.expr(x),
            ExprKind::Array(xs) | ExprKind::Tuple(xs) => xs.iter().for_each(|x| self.expr(x)),
            ExprKind::Repeat { elem, len } => {
                self.expr(elem);
                self.expr(len);
            }
            ExprKind::StructLit(s) => {
                for f in &s.fields {
                    self.expr(&f.value);
                }
                if let Some(b) = &s.base {
                    self.refuse_other(scodes::UNEXPECTED_TOKEN, b.span, "functional struct update `..base`");
                    self.expr(b);
                }
            }
            ExprKind::If(i) => self.if_expr(i),
            ExprKind::Match(m) => {
                self.expr(&m.scrutinee);
                for a in &m.arms {
                    self.pattern(&a.pattern);
                    self.expr(&a.body);
                }
            }
            ExprKind::Block(b) => self.block(b),
            ExprKind::Field { base, .. } | ExprKind::TupleField { base, .. } => self.expr(base),
            ExprKind::Index { base, index } => {
                self.expr(base);
                self.expr(index);
            }
            ExprKind::SeqUpdate { base, index, value } => {
                self.expr(base);
                self.expr(index);
                self.expr(value);
            }
            ExprKind::SeqSubrange { base, lo, hi } => {
                self.expr(base);
                self.expr(lo);
                self.expr(hi);
            }
            ExprKind::SeqPush { base, value: other } | ExprKind::SeqConcat { base, other } => {
                self.expr(base);
                self.expr(other);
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
            ExprKind::Closure(c) => {
                self.refuse(U::Closures, e.span);
                self.expr(&c.body);
            }
            ExprKind::Deref(x) => self.expr(x),
            // Views `e@` of arrays and slices are checked (spec02.rs); the parser refuses them
            // in executable code.
            ExprKind::View(x) => self.expr(x),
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
}
