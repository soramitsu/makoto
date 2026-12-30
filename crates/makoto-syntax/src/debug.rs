//! A deterministic S-expression printer for the AST, for tests, debugging and the
//! `--emit ast`-style tooling of other crates.
//!
//! Every node prints as `(head child…)` or as an atom. With `spans` enabled, each head and
//! atom is suffixed with `@lo..hi`. The notation, by node:
//!
//! * file `(file <role> item…)`; item `(item (doc "…")? (attr name arg…)* pub? <kind>)`;
//! * `(fn name (params (param x T) (ghost-param y U)…) (ret T)? (clauses …)? (body block)?)`,
//!   `(spec-fn …)`, `(lemma …)`, `(axiom …)`, `(struct S (field x T) (pub-field y U))`,
//!   `(enum E A B)`, `(type A T (where …)?)`, `(const N T e)`, `(use m x)`, `(mod m)`,
//!   `(example f (arg a (=> b)?)… (== v)?)`;
//! * clauses `(requires e)`, `(ensures e)`, `(decreases e…)`, `(uses io)`, `(invariant e)`;
//! * a specification root is wrapped as `(spec e)`;
//! * types `bool`, `u8`, `()`, `int`, `nat`, `(array T n)`, `(ref T)`, `(ref-mut T)`,
//!   `(slice T)`, `(slice-mut T)`, `(Option T)`, `(Seq T)`, paths as `a` / `m::a`;
//! * statements `(let x (: T)? e)`, `(let-mut …)`, `(ghost-let …)`, `(= place e)` (and the
//!   other assignment operators), `(expr e)` / `(expr-nosemi e)`, `(while c (clauses …)?
//!   block)`, `(return e?)`, `(assert e (by hint)?)`, `(assume e)`, `(proof block)`;
//! * proof steps `(let …)`, `(lemma-call f a…)`, `(proof-if c block (else …)?)`,
//!   `(proof-match s (arm pat block)…)`; hints `auto`, `(unfold f…)`, `(proof-block …)`;
//! * expressions: literals and paths as atoms, `(call f arg…)` with borrowed arguments as
//!   `(& e)` / `(&mut e)`, `(paren e)`, `(array e…)`, `(repeat e n)`,
//!   `(struct-lit S (x e)…)`, `(Some e)`, `None`, `(if c block (else …)?)`,
//!   `(match e (arm pat body)…)`, `(block stmt… (tail e)?)`, `(old e)`, `result`, `self`,
//!   `Seq::empty()`, `(. e f)`, `(index e i)`, `(len e)`, `(update s i v)`,
//!   `(subrange s a b)`, `(push s v)`, `(concat s t)`, `(neg e)`, `(not e)`, `(+ a b)` (the
//!   operator's text), `(chain a < b <= c)`, `(as e T)`, `(as% e T)`,
//!   `(forall (binders (x T) (i in lo hi)) body)`;
//! * patterns `_`, `(Some x)`, `(Some _)`, `None`, `E::A`, `-1`, `true`.
//!
//! The 0.2 additions print only when present, so a 0.1 tree prints as before: `partial`,
//! `(generics (T (bounds …)) (const N))`, `(self &mut)`, `(trait …)`, `(impl …)`, payload
//! variants `(V T…)` and `(V (field x T)…)`, `(tuple-struct T…)`, `(invariant s e)`, types
//! `(tuple …)`, `(inst Vec (args …))`, `(fn-type …)`, `Self`, `str`; statements `(loop …)`,
//! `(for …)`, `(break 'a)`, `(continue)`, `(let-pat …)`, `(label 'a)`; expressions `(tuple …)`,
//! `(tuple-field e 0)`, `(method e m …)`, `(? e)`, `(closure …)`, `(deref e)`, `(@ e)`,
//! `(subslice e (lo a)? (hi b)?)`, `(.. base)`; patterns `x`, `(mut x)`, `(tuple-struct P …)`,
//! `(struct-pat S …)`, `(tuple-pat …)`, `(or …)`, `(range lo hi)`.
//!
//! Layout-only facts (whether a match arm had a trailing comma) are not printed, so two files
//! that differ only in formatting print identically when `spans` is off.

use crate::ast::*;

/// An S-expression.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SExp {
    Atom(String),
    List(Vec<SExp>),
}

impl SExp {
    /// On one line.
    pub fn compact(&self) -> String {
        let mut out = String::new();
        self.write_compact(&mut out);
        out
    }

    fn write_compact(&self, out: &mut String) {
        match self {
            SExp::Atom(a) => out.push_str(a),
            SExp::List(items) => {
                out.push('(');
                for (i, it) in items.iter().enumerate() {
                    if i > 0 {
                        out.push(' ');
                    }
                    it.write_compact(out);
                }
                out.push(')');
            }
        }
    }

    /// Indented: a list that does not fit in 100 columns puts each child on its own line.
    pub fn pretty(&self) -> String {
        let mut out = String::new();
        self.write_pretty(0, &mut out);
        out.push('\n');
        out
    }

    // Measure only as far as the line budget. Like compact().len(), this counts
    // bytes, including the parentheses and one space between adjacent children.
    fn compact_remaining(&self, budget: usize) -> Option<usize> {
        match self {
            SExp::Atom(a) => budget.checked_sub(a.len()),
            SExp::List(items) => {
                let room = budget.checked_sub(2 + items.len().saturating_sub(1))?;
                items.iter().try_fold(room, |left, it| it.compact_remaining(left))
            }
        }
    }

    fn write_pretty(&self, indent: usize, out: &mut String) {
        match self {
            SExp::List(items) if items.len() > 1 && self.compact_remaining(100usize.saturating_sub(indent)).is_none() => {
                out.push('(');
                items[0].write_pretty(indent + 1, out);
                for it in &items[1..] {
                    out.push('\n');
                    out.extend(std::iter::repeat_n(' ', indent + 2));
                    it.write_pretty(indent + 2, out);
                }
                out.push(')');
            }
            _ => self.write_compact(out),
        }
    }
}

/// Print a whole file, indented.
pub fn print_file(file: &File, spans: bool) -> String {
    Printer { spans }.file(file).pretty()
}

/// Print one expression on one line.
pub fn print_expr(e: &Expr, spans: bool) -> String {
    Printer { spans }.expr(e).compact()
}

/// The S-expression of a whole file.
pub fn file_sexp(file: &File, spans: bool) -> SExp {
    Printer { spans }.file(file)
}

struct Printer {
    spans: bool,
}

fn atom(s: impl Into<String>) -> SExp {
    SExp::Atom(s.into())
}

impl Printer {
    fn head(&self, name: &str, span: Span) -> SExp {
        if self.spans {
            atom(format!("{name}@{}..{}", span.lo, span.hi))
        } else {
            atom(name)
        }
    }

    fn list(&self, name: &str, span: Span, children: Vec<SExp>) -> SExp {
        let mut v = Vec::with_capacity(children.len() + 1);
        v.push(self.head(name, span));
        v.extend(children);
        SExp::List(v)
    }

    fn ident(&self, i: &Ident) -> SExp {
        self.head(&i.name, i.span)
    }

    fn path_at(&self, p: &Path, span: Span) -> SExp {
        match &p.prefix {
            None => self.head(&p.name.name, span),
            Some(m) if self.spans => atom(format!("{}::{}@{}..{}", m.name, p.name.name, span.lo, span.hi)),
            Some(m) => atom(format!("{}::{}", m.name, p.name.name)),
        }
    }

    fn path(&self, p: &Path) -> SExp {
        self.path_at(p, p.span)
    }

    fn file(&self, f: &File) -> SExp {
        let mut v = vec![atom(f.role.as_str())];
        v.extend(f.items.iter().map(|i| self.item(i)));
        self.list("file", f.span, v)
    }

    fn item(&self, it: &Item) -> SExp {
        let mut v = Vec::new();
        if let Some(d) = &it.doc {
            let mut lines = vec![self.head("doc", d.span)];
            lines.extend(d.lines.iter().map(|l| atom(format!("{l:?}"))));
            v.push(SExp::List(lines));
        }
        for a in &it.attrs {
            let mut c = vec![self.ident(&a.name)];
            c.extend(a.args.iter().map(|x| self.ident(x)));
            v.push(self.list("attr", a.span, c));
        }
        if let Visibility::Pub(s) = it.vis {
            v.push(self.head("pub", s));
        }
        v.push(self.item_kind(&it.kind, it.span));
        self.list("item", it.span, v)
    }

    fn generics(&self, g: &Option<Generics>, v: &mut Vec<SExp>) {
        let Some(g) = g else { return };
        let mut c = vec![self.head("generics", g.span)];
        for p in &g.params {
            c.push(match &p.kind {
                GenericParamKind::Type { name, bounds } => {
                    let mut x = vec![self.ident(name)];
                    if !bounds.is_empty() {
                        let mut b = vec![atom("bounds")];
                        b.extend(bounds.iter().map(|b| self.bound(b)));
                        x.push(SExp::List(b));
                    }
                    SExp::List(x)
                }
                GenericParamKind::Const { name } => self.list("const", p.span, vec![self.ident(name)]),
            });
        }
        v.push(SExp::List(c));
    }

    fn bound(&self, b: &Bound) -> SExp {
        match &b.kind {
            BoundKind::Trait(t) => self.trait_ref(t),
            BoundKind::Fn { kind, params, ret } => {
                let mut v = vec![SExp::List(std::iter::once(atom("params")).chain(params.iter().map(|t| self.ty(t))).collect())];
                if let Some(r) = ret {
                    v.push(SExp::List(vec![atom("ret"), self.ty(r)]));
                }
                self.list(kind.as_str(), b.span, v)
            }
        }
    }

    fn trait_ref(&self, t: &TraitRef) -> SExp {
        match &t.args {
            None => self.path(&t.path),
            Some(a) => self.list("inst", t.span, vec![self.path(&t.path), self.generic_args(a)]),
        }
    }

    fn generic_args(&self, a: &GenericArgs) -> SExp {
        let mut v = Vec::new();
        for x in &a.args {
            v.push(match x {
                GenericArg::Type(t) => self.ty(t),
                GenericArg::Const(e) => SExp::List(vec![atom("const"), self.expr(e)]),
            });
        }
        self.list("args", a.span, v)
    }

    fn self_param(&self, s: &Option<SelfParam>, v: &mut Vec<SExp>) {
        if let Some(s) = s {
            let k = match s.kind {
                SelfKind::Value => "value",
                SelfKind::Ref => "&",
                SelfKind::RefMut => "&mut",
            };
            v.push(self.list("self", s.span, vec![atom(k)]));
        }
    }

    fn label(&self, l: &Option<Label>, v: &mut Vec<SExp>) {
        if let Some(l) = l {
            v.push(self.list("label", l.span, vec![atom(format!("'{}", l.name))]));
        }
    }

    fn fields(&self, fs: &[FieldDecl], v: &mut Vec<SExp>) {
        for f in fs {
            let name = if f.vis.is_pub() { "pub-field" } else { "field" };
            v.push(self.list(name, f.span, vec![self.ident(&f.name), self.ty(&f.ty)]));
        }
    }

    fn params(&self, ps: &[Param]) -> SExp {
        let mut v = vec![atom("params")];
        for p in ps {
            let name = if p.ghost.is_some() { "ghost-param" } else { "param" };
            v.push(self.list(name, p.span, vec![self.ident(&p.name), self.ty(&p.ty)]));
        }
        SExp::List(v)
    }

    fn clauses(&self, cs: &[Clause], v: &mut Vec<SExp>) {
        if cs.is_empty() {
            return;
        }
        let mut c = vec![atom("clauses")];
        c.extend(cs.iter().map(|x| self.clause(x)));
        v.push(SExp::List(c));
    }

    fn clause(&self, c: &Clause) -> SExp {
        let children = match &c.kind {
            ClauseKind::Requires(e) | ClauseKind::Ensures(e) | ClauseKind::Invariant(e) => {
                vec![self.spec(e)]
            }
            ClauseKind::Decreases(es) => es.iter().map(|e| self.spec(e)).collect(),
            ClauseKind::Uses(ids) => ids.iter().map(|i| self.ident(i)).collect(),
            ClauseKind::Writes { buf, lo, hi } => vec![self.ident(buf), self.spec(lo), self.spec(hi)],
        };
        self.list(c.kind.keyword(), c.span, children)
    }

    fn item_kind(&self, k: &ItemKind, span: Span) -> SExp {
        match k {
            ItemKind::Fn(f) => {
                let mut v = vec![self.ident(&f.name)];
                if let Some(s) = f.constant {
                    v.push(self.head("const", s));
                }
                if let Some(s) = f.partial {
                    v.push(self.head("partial", s));
                }
                self.generics(&f.generics, &mut v);
                self.self_param(&f.self_param, &mut v);
                v.push(self.params(&f.params));
                if let Some(r) = &f.ret {
                    v.push(SExp::List(vec![atom("ret"), self.ty(r)]));
                }
                self.clauses(&f.clauses, &mut v);
                if let Some(b) = &f.body {
                    v.push(SExp::List(vec![atom("body"), self.block(b)]));
                }
                self.list("fn", span, v)
            }
            ItemKind::SpecFn(f) => {
                let mut v = vec![self.ident(&f.name)];
                self.generics(&f.generics, &mut v);
                self.self_param(&f.self_param, &mut v);
                v.push(self.params(&f.params));
                v.push(SExp::List(vec![atom("ret"), self.ty(&f.ret)]));
                self.clauses(&f.clauses, &mut v);
                if let Some(b) = &f.body {
                    v.push(SExp::List(vec![atom("body"), self.spec(b)]));
                }
                self.list("spec-fn", span, v)
            }
            ItemKind::Lemma(l) => {
                let mut v = vec![self.ident(&l.name)];
                self.generics(&l.generics, &mut v);
                self.self_param(&l.self_param, &mut v);
                v.push(self.params(&l.params));
                self.clauses(&l.clauses, &mut v);
                if let Some(b) = &l.body {
                    v.push(SExp::List(vec![atom("body"), self.proof_block(b)]));
                }
                self.list("lemma", span, v)
            }
            ItemKind::Axiom(a) => {
                let mut v = vec![self.ident(&a.name)];
                self.generics(&a.generics, &mut v);
                v.push(self.params(&a.params));
                self.clauses(&a.clauses, &mut v);
                self.list("axiom", span, v)
            }
            ItemKind::Struct(s) => {
                let mut v = vec![self.ident(&s.name)];
                self.generics(&s.generics, &mut v);
                self.fields(&s.fields, &mut v);
                if let Some(ts) = &s.tuple {
                    let mut c = vec![atom("tuple-struct")];
                    c.extend(ts.iter().map(|t| self.ty(t)));
                    v.push(SExp::List(c));
                }
                if let Some(inv) = &s.invariant {
                    v.push(self.list("invariant", inv.span, vec![self.ident(&inv.binder), self.spec(&inv.pred)]));
                }
                self.list("struct", span, v)
            }
            ItemKind::Enum(e) => {
                let mut v = vec![self.ident(&e.name)];
                self.generics(&e.generics, &mut v);
                for x in &e.variants {
                    v.push(match &x.fields {
                        VariantFields::Unit => self.ident(&x.name),
                        VariantFields::Tuple(ts) => self.list(&x.name.name, x.span, ts.iter().map(|t| self.ty(t)).collect()),
                        VariantFields::Named(fs) => {
                            let mut c = Vec::new();
                            self.fields(fs, &mut c);
                            self.list(&x.name.name, x.span, c)
                        }
                    });
                }
                self.list("enum", span, v)
            }
            ItemKind::TypeAlias(t) => {
                let mut v = vec![self.ident(&t.name)];
                self.generics(&t.generics, &mut v);
                v.push(self.ty(&t.ty));
                if let Some(r) = &t.refinement {
                    v.push(SExp::List(vec![atom("where"), self.spec(r)]));
                }
                self.clauses(&t.clauses, &mut v);
                self.list("type", span, v)
            }
            ItemKind::Trait(t) => {
                let mut v = vec![self.ident(&t.name)];
                self.generics(&t.generics, &mut v);
                if !t.bounds.is_empty() {
                    let mut b = vec![atom("bounds")];
                    b.extend(t.bounds.iter().map(|b| self.bound(b)));
                    v.push(SExp::List(b));
                }
                v.extend(t.items.iter().map(|i| self.item(i)));
                self.list("trait", span, v)
            }
            ItemKind::Impl(i) => {
                let mut v = Vec::new();
                self.generics(&i.generics, &mut v);
                if let Some(t) = &i.trait_ref {
                    v.push(SExp::List(vec![atom("for"), self.trait_ref(t)]));
                }
                v.push(self.ty(&i.self_ty));
                v.extend(i.items.iter().map(|i| self.item(i)));
                self.list("impl", span, v)
            }
            ItemKind::Const(c) => {
                self.list("const", span, vec![self.ident(&c.name), self.ty(&c.ty), self.expr(&c.value)])
            }
            ItemKind::Example(e) => {
                let mut v = vec![self.path(&e.callee)];
                for a in &e.args {
                    let mut c = vec![self.spec(&a.before)];
                    if let Some(after) = &a.after {
                        c.push(SExp::List(vec![atom("=>"), self.spec(after)]));
                    }
                    v.push(self.list("arg", a.span, c));
                }
                if let Some(o) = &e.outcome {
                    v.push(self.list(o.cmp.spelling(), o.cmp_span, vec![self.spec(&o.value)]));
                }
                self.list("example", span, v)
            }
            ItemKind::Use(u) => {
                let names = match &u.names {
                    UseNames::One(name) => self.ident(name),
                    UseNames::Group { names, span } => self.list("group", *span, names.iter().map(|n| self.ident(n)).collect()),
                };
                self.list("use", span, vec![self.ident(&u.module), names])
            }
            ItemKind::Mod(m) => self.list("mod", span, vec![self.ident(&m.name)]),
        }
    }

    fn ty(&self, t: &Type) -> SExp {
        match &t.kind {
            TypeKind::Bool => self.head("bool", t.span),
            TypeKind::Int(i) => self.head(i.as_str(), t.span),
            TypeKind::Unit => self.head("()", t.span),
            TypeKind::MathInt => self.head("int", t.span),
            TypeKind::Nat => self.head("nat", t.span),
            TypeKind::Path(p) => self.path(p),
            TypeKind::Array { elem, len } => self.list("array", t.span, vec![self.ty(elem), self.expr(len)]),
            TypeKind::Ref { mutable, referent } => {
                self.list(if *mutable { "ref-mut" } else { "ref" }, t.span, vec![self.ty(referent)])
            }
            TypeKind::SliceRef { mutable, elem } => {
                self.list(if *mutable { "slice-mut" } else { "slice" }, t.span, vec![self.ty(elem)])
            }
            TypeKind::Option(x) => self.list("Option", t.span, vec![self.ty(x)]),
            TypeKind::Seq(x) => self.list("Seq", t.span, vec![self.ty(x)]),
            TypeKind::Tuple(xs) => self.list("tuple", t.span, xs.iter().map(|x| self.ty(x)).collect()),
            TypeKind::Instance { path, args } => {
                self.list("inst", t.span, vec![self.path(path), self.generic_args(args)])
            }
            TypeKind::Fn(f) => {
                let mut v = Vec::new();
                if let Some(s) = f.partial {
                    v.push(self.head("partial", s));
                }
                for p in &f.params {
                    v.push(match &p.name {
                        Some(n) => self.list(&n.name, p.span, vec![self.ty(&p.ty)]),
                        None => self.ty(&p.ty),
                    });
                }
                if let Some(r) = &f.ret {
                    v.push(SExp::List(vec![atom("ret"), self.ty(r)]));
                }
                self.list("fn-type", t.span, v)
            }
            TypeKind::SelfType => self.head("Self", t.span),
            TypeKind::Str => self.head("str", t.span),
        }
    }

    fn spec(&self, e: &SpecExpr) -> SExp {
        SExp::List(vec![atom("spec"), self.expr(&e.expr)])
    }

    fn block(&self, b: &Block) -> SExp {
        let mut v: Vec<SExp> = b.stmts.iter().map(|s| self.stmt(s)).collect();
        if let Some(t) = &b.tail {
            v.push(SExp::List(vec![atom("tail"), self.expr(t)]));
        }
        self.list("block", b.span, v)
    }

    fn opt_ty(&self, t: &Option<Type>, v: &mut Vec<SExp>) {
        if let Some(t) = t {
            v.push(SExp::List(vec![atom(":"), self.ty(t)]));
        }
    }

    fn stmt(&self, s: &Stmt) -> SExp {
        match &s.kind {
            StmtKind::Let(l) => {
                let mut v = vec![self.ident(&l.name)];
                self.opt_ty(&l.ty, &mut v);
                v.push(self.expr(&l.init));
                self.list(if l.mutable.is_some() { "let-mut" } else { "let" }, s.span, v)
            }
            StmtKind::GhostLet(g) => {
                let mut v = vec![self.ident(&g.name)];
                self.opt_ty(&g.ty, &mut v);
                v.push(self.spec(&g.init));
                self.list("ghost-let", s.span, v)
            }
            StmtKind::Assign(a) => {
                self.list(a.op.as_str(), s.span, vec![self.expr(&a.place), self.expr(&a.value)])
            }
            StmtKind::Expr(e) => {
                self.list(if e.semi { "expr" } else { "expr-nosemi" }, s.span, vec![self.expr(&e.expr)])
            }
            StmtKind::While(w) => {
                let mut v = Vec::new();
                self.label(&w.label, &mut v);
                if let Some(p) = &w.let_pattern {
                    v.push(SExp::List(vec![atom("let"), self.pattern(p)]));
                }
                v.push(self.expr(&w.cond));
                self.clauses(&w.clauses, &mut v);
                v.push(self.block(&w.body));
                self.list(if w.unroll { "unroll-while" } else { "while" }, s.span, v)
            }
            StmtKind::Loop(l) => {
                let mut v = Vec::new();
                self.label(&l.label, &mut v);
                self.clauses(&l.clauses, &mut v);
                v.push(self.block(&l.body));
                self.list("loop", s.span, v)
            }
            StmtKind::For(f) => {
                let mut v = Vec::new();
                self.label(&f.label, &mut v);
                v.push(match &f.pat.kind {
                    ForPatKind::Name(n) => self.ident(n),
                    ForPatKind::Tuple(ns) => self.list("tuple-pat", f.pat.span, ns.iter().map(|n| self.ident(n)).collect()),
                    ForPatKind::Wildcard => self.head("_", f.pat.span),
                });
                v.push(match &f.iter {
                    ForIter::Range { lo, hi, inclusive } => {
                        SExp::List(vec![atom(if *inclusive { "..=" } else { ".." }), self.expr(lo), self.expr(hi)])
                    }
                    ForIter::Borrow { kind, place, span } => {
                        self.list(if *kind == BorrowKind::Mut { "&mut" } else { "&" }, *span, vec![self.expr(place)])
                    }
                    ForIter::Expr(e) => self.expr(e),
                });
                self.clauses(&f.clauses, &mut v);
                v.push(self.block(&f.body));
                self.list("for", s.span, v)
            }
            StmtKind::Break(l) | StmtKind::Continue(l) => {
                let name = if matches!(s.kind, StmtKind::Break(_)) { "break" } else { "continue" };
                let v = l.iter().map(|l| self.head(&format!("'{}", l.name), l.span)).collect();
                self.list(name, s.span, v)
            }
            StmtKind::LetPattern(l) => {
                let mut v = vec![self.pattern(&l.pattern)];
                self.opt_ty(&l.ty, &mut v);
                v.push(self.expr(&l.init));
                if let Some(b) = &l.else_block {
                    v.push(SExp::List(vec![atom("else"), self.block(b)]));
                }
                self.list("let-pat", s.span, v)
            }
            StmtKind::Return(e) => self.list("return", s.span, e.iter().map(|e| self.expr(e)).collect()),
            StmtKind::Assert(a) => self.assert(a, s.span),
            StmtKind::Assume(e) => self.list("assume", s.span, vec![self.spec(e)]),
            StmtKind::Proof(p) => self.list("proof", s.span, vec![self.proof_block(p)]),
        }
    }

    fn assert(&self, a: &AssertStmt, span: Span) -> SExp {
        let mut v = vec![self.spec(&a.expr)];
        if let Some(h) = &a.hint {
            let hint = match &h.kind {
                HintKind::Auto => self.head("auto", h.span),
                HintKind::Arith => self.head("arith", h.span),
                HintKind::Bits => self.head("bits", h.span),
                HintKind::Compute => self.head("compute", h.span),
                HintKind::Unfold(ps) => self.list("unfold", h.span, ps.iter().map(|p| self.path(p)).collect()),
                HintKind::Block(b) => self.proof_block(b),
            };
            v.push(SExp::List(vec![atom("by"), hint]));
        }
        self.list("assert", span, v)
    }

    fn proof_block(&self, b: &ProofBlock) -> SExp {
        self.list("proof-block", b.span, b.steps.iter().map(|s| self.proof_step(s)).collect())
    }

    fn proof_step(&self, s: &ProofStep) -> SExp {
        match &s.kind {
            ProofStepKind::Assert(a) => self.assert(a, s.span),
            ProofStepKind::Assume(e) => self.list("assume", s.span, vec![self.spec(e)]),
            ProofStepKind::Let(l) => {
                let mut v = vec![self.ident(&l.name)];
                self.opt_ty(&l.ty, &mut v);
                v.push(self.spec(&l.init));
                self.list("let", s.span, v)
            }
            ProofStepKind::Call(c) => {
                let mut v = vec![self.path(&c.callee)];
                v.extend(c.args.iter().map(|a| self.spec(a)));
                self.list("lemma-call", s.span, v)
            }
            ProofStepKind::If(i) => self.proof_if(i),
            ProofStepKind::Match(m) => {
                let mut v = vec![self.spec(&m.scrutinee)];
                for a in &m.arms {
                    v.push(self.list("arm", a.span, vec![self.pattern(&a.pattern), self.proof_block(&a.body)]));
                }
                self.list("proof-match", s.span, v)
            }
        }
    }

    fn proof_if(&self, i: &ProofIf) -> SExp {
        let mut v = vec![self.spec(&i.cond), self.proof_block(&i.then_block)];
        match &i.else_branch {
            Some(ProofElse::If(e)) => v.push(SExp::List(vec![atom("else"), self.proof_if(e)])),
            Some(ProofElse::Block(b)) => v.push(SExp::List(vec![atom("else"), self.proof_block(b)])),
            None => {}
        }
        self.list("proof-if", i.span, v)
    }

    fn pattern(&self, p: &Pattern) -> SExp {
        match &p.kind {
            PatternKind::Wildcard => self.head("_", p.span),
            PatternKind::OptionSome(SomeBinding::Name(n)) => self.list("Some", p.span, vec![self.ident(n)]),
            PatternKind::OptionSome(SomeBinding::Wildcard(s)) => {
                self.list("Some", p.span, vec![self.head("_", *s)])
            }
            PatternKind::OptionSome(SomeBinding::Pattern(x)) => self.list("Some", p.span, vec![self.pattern(x)]),
            PatternKind::Binding { mutable: None, name } => self.ident(name),
            PatternKind::Binding { mutable: Some(_), name } => self.list("mut", p.span, vec![self.ident(name)]),
            PatternKind::TupleStruct { path, elems } => {
                let mut v = vec![self.path(path)];
                v.extend(elems.iter().map(|x| self.pattern(x)));
                self.list("tuple-struct", p.span, v)
            }
            PatternKind::Struct { path, fields, rest } => {
                let mut v = vec![self.path(path)];
                for f in fields {
                    v.push(self.list(&f.name.name, f.span, f.pattern.iter().map(|x| self.pattern(x)).collect()));
                }
                if *rest {
                    v.push(atom(".."));
                }
                self.list("struct-pat", p.span, v)
            }
            PatternKind::Tuple(xs) => self.list("tuple-pat", p.span, xs.iter().map(|x| self.pattern(x)).collect()),
            PatternKind::Or(xs) => self.list("or", p.span, xs.iter().map(|x| self.pattern(x)).collect()),
            PatternKind::Range { lo, hi } => {
                let b = |r: &RangeBound| self.head(&format!("{}{}", if r.negative { "-" } else { "" }, r.lit.text), r.span);
                self.list("range", p.span, vec![b(lo), b(hi)])
            }
            PatternKind::OptionNone => self.head("None", p.span),
            PatternKind::Variant { enum_name, variant } => {
                self.head(&format!("{}::{}", enum_name.name, variant.name), p.span)
            }
            PatternKind::Int { negative, lit } => {
                self.head(&format!("{}{}", if *negative { "-" } else { "" }, lit.text), p.span)
            }
            PatternKind::Bool(b) => self.head(if *b { "true" } else { "false" }, p.span),
        }
    }

    fn args(&self, args: &[Arg], v: &mut Vec<SExp>) {
        for a in args {
            v.push(match a.borrow {
                None => self.expr(&a.expr),
                Some(BorrowKind::Shared) => self.list("&", a.span, vec![self.expr(&a.expr)]),
                Some(BorrowKind::Mut) => self.list("&mut", a.span, vec![self.expr(&a.expr)]),
            });
        }
    }

    fn if_expr(&self, i: &IfExpr) -> SExp {
        let mut v = Vec::new();
        if let Some(p) = &i.let_pattern {
            v.push(SExp::List(vec![atom("let"), self.pattern(p)]));
        }
        v.push(self.expr(&i.cond));
        v.push(self.block(&i.then_block));
        match &i.else_branch {
            Some(Else::If(e)) => v.push(SExp::List(vec![atom("else"), self.if_expr(e)])),
            Some(Else::Block(b)) => v.push(SExp::List(vec![atom("else"), self.block(b)])),
            None => {}
        }
        self.list("if", i.span, v)
    }

    fn expr(&self, e: &Expr) -> SExp {
        let sp = e.span;
        match &e.kind {
            ExprKind::Int(l) => self.head(&l.text, sp),
            ExprKind::Bool(b) => self.head(if *b { "true" } else { "false" }, sp),
            ExprKind::Str(s) | ExprKind::ByteString(s) => self.head(&s.text, sp),
            ExprKind::Unit => self.head("()", sp),
            ExprKind::Path(p) => self.path_at(p, sp),
            ExprKind::Call(c) => {
                let mut v = vec![self.path(&c.callee)];
                if let Some(g) = &c.generics {
                    v.push(self.generic_args(g));
                }
                self.args(&c.args, &mut v);
                self.list("call", sp, v)
            }
            ExprKind::IntBound { ty, bound } => self.head(&format!("{}::{}", ty.as_str(), bound.as_str()), sp),
            ExprKind::Paren(x) => self.list("paren", sp, vec![self.expr(x)]),
            ExprKind::Array(xs) => self.list("array", sp, xs.iter().map(|x| self.expr(x)).collect()),
            ExprKind::Repeat { elem, len } => self.list("repeat", sp, vec![self.expr(elem), self.expr(len)]),
            ExprKind::StructLit(s) => {
                let mut v = vec![self.path(&s.path)];
                for f in &s.fields {
                    v.push(self.list(&f.name.name, f.span, vec![self.expr(&f.value)]));
                }
                if let Some(b) = &s.base {
                    v.push(SExp::List(vec![atom(".."), self.expr(b)]));
                }
                self.list("struct-lit", sp, v)
            }
            ExprKind::OptionSome(x) => self.list("Some", sp, vec![self.expr(x)]),
            ExprKind::OptionNone => self.head("None", sp),
            ExprKind::If(i) => self.if_expr(i),
            ExprKind::Match(m) => {
                let mut v = vec![self.expr(&m.scrutinee)];
                for a in &m.arms {
                    v.push(self.list("arm", a.span, vec![self.pattern(&a.pattern), self.expr(&a.body)]));
                }
                self.list("match", sp, v)
            }
            ExprKind::Block(b) => self.block(b),
            ExprKind::Unreachable => self.head("unreachable", sp),
            ExprKind::Old(x) => self.list("old", sp, vec![self.expr(x)]),
            ExprKind::Result => self.head("result", sp),
            ExprKind::SelfValue => self.head("self", sp),
            ExprKind::SeqEmpty => self.head("Seq::empty()", sp),
            ExprKind::Field { base, field } => self.list(".", sp, vec![self.expr(base), self.ident(field)]),
            ExprKind::Index { base, index } => self.list("index", sp, vec![self.expr(base), self.expr(index)]),
            ExprKind::Len(b) => self.list("len", sp, vec![self.expr(b)]),
            ExprKind::SeqUpdate { base, index, value } => {
                self.list("update", sp, vec![self.expr(base), self.expr(index), self.expr(value)])
            }
            ExprKind::SeqSubrange { base, lo, hi } => {
                self.list("subrange", sp, vec![self.expr(base), self.expr(lo), self.expr(hi)])
            }
            ExprKind::SeqPush { base, value } => self.list("push", sp, vec![self.expr(base), self.expr(value)]),
            ExprKind::SeqConcat { base, other } => {
                self.list("concat", sp, vec![self.expr(base), self.expr(other)])
            }
            ExprKind::Unary { op, operand, .. } => {
                let name = match op {
                    UnaryOp::Neg => "neg",
                    UnaryOp::Not => "not",
                };
                self.list(name, sp, vec![self.expr(operand)])
            }
            ExprKind::Binary { op, lhs, rhs, .. } => self.list(op.as_str(), sp, vec![self.expr(lhs), self.expr(rhs)]),
            ExprKind::Chain { first, rest } => {
                let mut v = vec![self.expr(first)];
                for l in rest {
                    v.push(self.head(l.op.as_str(), l.op_span));
                    v.push(self.expr(&l.operand));
                }
                self.list("chain", sp, v)
            }
            ExprKind::Cast { expr, kind, ty, .. } => self.list(kind.as_str(), sp, vec![self.expr(expr), self.ty(ty)]),
            ExprKind::Quant(q) => {
                let mut bs = vec![atom("binders")];
                for b in &q.binders {
                    let c = match &b.kind {
                        BinderKind::Typed(t) => vec![self.ty(t)],
                        BinderKind::Range { lo, hi } => vec![atom("in"), self.expr(lo), self.expr(hi)],
                    };
                    bs.push(self.list(&b.name.name, b.span, c));
                }
                self.list(q.kind.as_str(), sp, vec![SExp::List(bs), self.expr(&q.body)])
            }
            ExprKind::Tuple(xs) => self.list("tuple", sp, xs.iter().map(|x| self.expr(x)).collect()),
            ExprKind::TupleField { base, index, index_span } => {
                self.list("tuple-field", sp, vec![self.expr(base), self.head(&index.to_string(), *index_span)])
            }
            ExprKind::MethodCall(m) => {
                let mut v = vec![self.expr(&m.receiver), self.ident(&m.method)];
                if let Some(g) = &m.generics {
                    v.push(self.generic_args(g));
                }
                self.args(&m.args, &mut v);
                self.list("method", sp, v)
            }
            ExprKind::Try(x) => self.list("?", sp, vec![self.expr(x)]),
            ExprKind::Closure(c) => {
                let mut v = Vec::new();
                if let Some(s) = c.is_move {
                    v.push(self.head("move", s));
                }
                let mut ps = vec![atom("params")];
                for p in &c.params {
                    ps.push(self.list(&p.name.name, p.span, p.ty.iter().map(|t| self.ty(t)).collect()));
                }
                v.push(SExp::List(ps));
                if let Some(r) = &c.ret {
                    v.push(SExp::List(vec![atom("ret"), self.ty(r)]));
                }
                self.clauses(&c.clauses, &mut v);
                v.push(self.expr(&c.body));
                self.list("closure", sp, v)
            }
            ExprKind::Deref(x) => self.list("deref", sp, vec![self.expr(x)]),
            ExprKind::View(x) => self.list("@", sp, vec![self.expr(x)]),
            ExprKind::Subslice { base, lo, hi } => {
                let mut v = vec![self.expr(base)];
                if let Some(l) = lo {
                    v.push(SExp::List(vec![atom("lo"), self.expr(l)]));
                }
                if let Some(h) = hi {
                    v.push(SExp::List(vec![atom("hi"), self.expr(h)]));
                }
                self.list("subslice", sp, v)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pretty_preserves_byte_width_indent_and_single_child_lists() {
        let exact = "é".repeat(48);
        let pair = SExp::List(vec![atom("x"), atom(&exact)]);
        assert_eq!(pair.compact().len(), 100);
        assert_eq!(pair.pretty(), format!("(x {exact})\n"));
        assert_eq!(SExp::List(vec![atom("root"), pair]).pretty(), format!("(root\n  (x\n    {exact}))\n"));
        assert_eq!(SExp::List(vec![atom("x"), atom(format!("{exact}a"))]).pretty(), format!("(x\n  {exact}a)\n"));
        assert_eq!(SExp::List(vec![atom("a".repeat(120))]).pretty(), format!("({})\n", "a".repeat(120)));
        assert_eq!(SExp::List(Vec::new()).pretty(), "()\n");
    }
}
