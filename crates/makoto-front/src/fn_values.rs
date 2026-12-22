//! Defunctionalisation (ch. 01 §8.8, ch. 03 §6.1 and ch. 04 §9.5).
//!
//! A private function alias with known coercions becomes an owned enum and a
//! dispatch function. Both go through the ordinary checker, including contracts,
//! ownership, the call graph and effects. Every arm is a separate call and return
//! at the first coercion span. Source identifiers cannot spell the generated names.
//! Unsupported forms remain in the tree for the services gate to diagnose.

use crate::body::ItemCx;
use crate::codes;
use crate::env::{Def, Env};
use makoto_base::{digest, Diagnostic, Diagnostics, DigestKind};
use makoto_core::{names, Ty};
use makoto_syntax::ast::*;
use std::collections::{BTreeMap, BTreeSet};

struct Family {
    name: Ident,
    sig: FnType,
    clauses: Vec<Clause>,
    targets: Vec<Target>,
}

/// One distinct coercion, recorded as its arm is generated. Keep the concrete
/// target and the number of hidden arguments for exact type checking.
pub(crate) struct Coercion {
    dispatch: String,
    target: Ident,
    captures: usize,
}

struct Target {
    function: Ident,
    captures: Vec<(Ident, Type)>,
}

pub(crate) fn ident(name: impl Into<String>, span: Span) -> Ident {
    Ident { name: name.into(), span }
}

pub(crate) fn path(name: &Ident) -> Path {
    Path {
        prefix: None,
        name: name.clone(),
        span: name.span,
    }
}

pub(crate) fn value(name: &Ident) -> Expr {
    Expr {
        kind: ExprKind::Path(path(name)),
        span: name.span,
    }
}

pub(crate) fn parameter(name: Ident, ty: Type) -> Param {
    Param {
        span: name.span,
        name,
        ty,
        ghost: None,
    }
}

pub(crate) fn arg(expr: Expr, borrow: Option<BorrowKind>) -> Arg {
    Arg {
        span: expr.span,
        expr,
        borrow,
    }
}

pub(crate) fn item(kind: ItemKind, span: Span) -> Item {
    Item {
        vis: Visibility::Private,
        doc: None,
        attrs: vec![],
        kind,
        span,
    }
}

fn type_path(name: &Ident) -> Type {
    Type {
        kind: TypeKind::Path(path(name)),
        span: name.span,
    }
}

pub(crate) fn reference(ty: Type) -> Type {
    Type {
        span: ty.span,
        kind: TypeKind::Ref {
            mutable: false,
            referent: Box::new(ty),
        },
    }
}

pub(crate) fn borrow(ty: &Type) -> Option<BorrowKind> {
    match &ty.kind {
        TypeKind::Ref { mutable, .. } | TypeKind::SliceRef { mutable, .. } => {
            Some(if *mutable { BorrowKind::Mut } else { BorrowKind::Shared })
        }
        _ => None,
    }
}

pub(crate) fn dispatch(name: &str) -> bool {
    name.starts_with("{fn#") && name.ends_with("}::call")
}

impl Family {
    fn variant(&self, n: usize, span: Span) -> Path {
        Path {
            prefix: Some(self.name.clone()),
            name: ident(format!("Target{n}"), span),
            span,
        }
    }

    fn construct(&mut self, target: Target) -> Expr {
        let span = target.function.span;
        let n = self
            .targets
            .iter()
            .position(|t| t.function.name == target.function.name)
            .unwrap_or_else(|| {
                self.targets.push(target);
                self.targets.len() - 1
            });
        let captures = &self.targets[n].captures;
        let kind = if captures.is_empty() {
            ExprKind::Path(self.variant(n, span))
        } else {
            let args = captures.iter().map(|(x, _)| arg(value(x), None)).collect();
            ExprKind::Call(Call {
                callee: self.variant(n, span),
                generics: None,
                args,
            })
        };
        Expr { kind, span }
    }

    fn emit(self, items: &mut Vec<Item>, reserved: &BTreeSet<String>, coercions: &mut Vec<Coercion>) {
        let span = self.name.span;
        // These local names have to be valid logic identifiers. Freshen them
        // against all user parameters and the free identifiers in the clauses.

        let mut serial = 0usize;
        let mut fresh = |span| loop {
            let n = format!("mkDispatchArg{serial}");
            serial += 1;
            if !reserved.contains(&n) {
                break ident(n, span);
            }
        };
        let receiver = fresh(span);
        let mut params = vec![parameter(receiver.clone(), reference(type_path(&self.name)))];
        for x in &self.sig.params {
            params.push(parameter(x.name.clone().unwrap_or_else(|| fresh(x.span)), x.ty.clone()));
        }
        let name = ident(format!("{}::call", self.name.name), span);
        let mut variants = Vec::new();
        let mut arms = Vec::new();
        for (i, target) in self.targets.iter().enumerate() {
            let span = target.function.span;
            coercions.push(Coercion {
                dispatch: name.name.clone(),
                target: target.function.clone(),
                captures: target.captures.len(),
            });
            let v = self.variant(i, span);
            let mut args = Vec::new();
            let (fields, kind) = if target.captures.is_empty() {
                (
                    VariantFields::Unit,
                    PatternKind::Variant {
                        enum_name: self.name.clone(),
                        variant: v.name.clone(),
                    },
                )
            } else {
                let mut elems = Vec::new();
                let mut fields = Vec::new();
                for (_, t) in &target.captures {
                    let name = fresh(span);
                    args.push(arg(value(&name), Some(BorrowKind::Shared)));
                    elems.push(Pattern {
                        kind: PatternKind::Binding { mutable: None, name },
                        span,
                    });
                    fields.push(t.clone());
                }
                (VariantFields::Tuple(fields), PatternKind::TupleStruct { path: v.clone(), elems })
            };
            variants.push(Variant {
                name: v.name,
                fields,
                span,
            });
            args.extend(params.iter().skip(1).map(|p| arg(value(&p.name), borrow(&p.ty))));
            let call = Expr {
                kind: ExprKind::Call(Call {
                    callee: path(&target.function),
                    generics: None,
                    args,
                }),
                span,
            };
            let stmt = Stmt {
                kind: StmtKind::Return(Some(call)),
                span,
            };
            let body = Expr {
                kind: ExprKind::Block(Block {
                    stmts: vec![stmt],
                    tail: None,
                    span,
                }),
                span,
            };
            arms.push(Arm {
                pattern: Pattern { kind, span },
                body,
                span,
                comma: true,
            });
        }
        let kind = ExprKind::Match(MatchExpr {
            scrutinee: Box::new(value(&receiver)),
            arms,
        });
        let body = Block {
            stmts: Vec::new(),
            tail: Some(Box::new(Expr { kind, span })),
            span,
        };
        items.push(item(
            ItemKind::Enum(EnumItem {
                name: self.name,
                generics: None,
                variants,
            }),
            span,
        ));
        items.push(item(
            ItemKind::Fn(FnItem {
                constant: None,
                partial: self.sig.partial,
                name,
                generics: None,
                self_param: None,
                params,
                ret: self.sig.ret.map(|t| *t),
                clauses: self.clauses,
                body: Some(body),
            }),
            span,
        ));
    }
}

/// A closure with just an arithmetic expression also advertises that expression
/// as its result. Its proof is checked in the same way as a source postcondition.
fn simple_expression(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Path(_) | ExprKind::Bool(_) | ExprKind::Int(_) | ExprKind::IntBound { .. } => true,
        ExprKind::Paren(x) | ExprKind::Unary { operand: x, .. } | ExprKind::Field { base: x, .. } => simple_expression(x),
        ExprKind::Binary { lhs, rhs, .. } => simple_expression(lhs) && simple_expression(rhs),
        _ => false,
    }
}

fn lift(c: &Closure, name: Ident, family: &Family, captures: &[(Ident, Type)]) -> Item {
    let span = name.span;
    let mut params: Vec<_> = captures.iter().map(|(n, t)| parameter(n.clone(), reference(t.clone()))).collect();
    params.extend(
        c.params
            .iter()
            .zip(&family.sig.params)
            .map(|(p, expected)| parameter(p.name.clone(), p.ty.clone().unwrap_or_else(|| expected.ty.clone()))),
    );
    let ret = c.ret.clone().or_else(|| family.sig.ret.as_deref().cloned());
    let body = match &c.body.kind {
        ExprKind::Block(b) => b.clone(),
        _ => Block {
            stmts: vec![],
            tail: Some(c.body.clone()),
            span,
        },
    };
    let mut clauses = c.clauses.clone();
    if clauses.is_empty() && body.stmts.is_empty() && ret.as_ref().is_some_and(|t| !matches!(t.kind, TypeKind::Unit)) {
        if let Some(e) = body.tail.as_ref().filter(|e| simple_expression(e)) {
            let lhs = Box::new(Expr {
                kind: ExprKind::Result,
                span: e.span,
            });
            let expr = Expr {
                kind: ExprKind::Binary {
                    op: BinaryOp::Eq,
                    op_span: e.span,
                    lhs,
                    rhs: e.clone(),
                },
                span: e.span,
            };
            clauses.push(Clause {
                kind: ClauseKind::Ensures(SpecExpr { expr }),
                span: e.span,
            });
        }
    }
    item(
        ItemKind::Fn(FnItem {
            constant: None,
            partial: None,
            name,
            generics: None,
            self_param: None,
            params,
            ret,
            clauses,
            body: Some(body),
        }),
        span,
    )
}

pub(crate) fn expand(file: &mut File, source: &str, diags: &mut Diagnostics, coercions: &mut Vec<Coercion>) {
    if file.role != FileRole::Impl {
        return;
    }
    let mut families = BTreeMap::new();
    let mut functions = BTreeSet::new();
    for it in &file.items {
        match &it.kind {
            ItemKind::Fn(f) if f.generics.is_none() => {
                functions.insert(f.name.name.clone());
            }
            ItemKind::TypeAlias(a) if !it.vis.is_pub() && a.generics.is_none() && a.refinement.is_none() => {
                let TypeKind::Fn(sig) = &a.ty.kind else { continue };
                let canonical = File {
                    role: file.role,
                    items: vec![item(it.kind.clone(), it.span)],
                    span: it.span,
                };
                let text = makoto_syntax::debug::print_file(&canonical, false);
                let hash = digest(DigestKind::Definitions, text.as_bytes()).to_hex();
                families.insert(
                    a.name.name.clone(),
                    Family {
                        name: ident(names::fn_type_name(&hash), a.name.span),
                        sig: sig.clone(),
                        clauses: a.clauses.clone(),
                        targets: Vec::new(),
                    },
                );
            }
            _ => {}
        }
    }
    if families.is_empty() && !source.contains("with_lock") && !source.contains("spawn") {
        return;
    }
    let concurrent = crate::conc::Callbacks::new(file);
    let reserved = makoto_syntax::lexer::lex(file.span.file, source)
        .tokens
        .into_iter()
        .filter_map(|t| match t.kind {
            makoto_syntax::lexer::TokenKind::Ident(x) => Some(x),
            _ => None,
        })
        .collect();
    let mut lifted = Vec::new();
    for it in &mut file.items {
        let ItemKind::Fn(f) = &mut it.kind else { continue };
        let Some(body) = &mut f.body else { continue };
        let mut locals: BTreeMap<_, _> = f.params.iter().map(|p| (p.name.name.clone(), Some(p.ty.clone()))).collect();
        let mut k = 0;
        for s in &mut body.stmts {
            if f.generics.is_none() {
                concurrent.enclosing(&f.name.name, &mut lifted, diags).statement(s, &locals, &mut k);
            }
            let StmtKind::Let(binding) = &mut s.kind else {
                // Pattern bindings complicate free variable analysis. Leave the
                // remainder of the block to ordinary checking and the gate.
                if matches!(s.kind, StmtKind::LetPattern(_)) {
                    break;
                }
                if let StmtKind::GhostLet(l) = &s.kind {
                    locals.insert(l.name.name.clone(), None);
                }
                continue;
            };
            if let Some(Type {
                kind: TypeKind::Path(p), ..
            }) = &binding.ty
            {
                if let Some(family) = families.get_mut(&p.name.name).filter(|_| p.prefix.is_none()) {
                    let span = binding.init.span;
                    match &binding.init.kind {
                        ExprKind::Path(g)
                            if g.prefix.is_none() && !locals.contains_key(&g.name.name) && functions.contains(&g.name.name) =>
                        {
                            binding.init = family.construct(Target {
                                function: g.name.clone(),
                                captures: vec![],
                            });
                        }
                        ExprKind::Closure(c) if c.is_move.is_none() => {
                            diags.push(Diagnostic::error(
                                codes::ESCAPING_SCOPED_CLOSURE,
                                span,
                                "a stored closure must own its captures; use `move`",
                            ));
                        }
                        ExprKind::Closure(c) if c.params.len() != family.sig.params.len() => {
                            diags.push(Diagnostic::error(
                                codes::FN_COERCION_MISMATCH,
                                span,
                                "closure arity differs from the function type",
                            ));
                        }
                        ExprKind::Closure(c) if f.generics.is_none() => {
                            let Some(captures) = captures(c, &locals) else { continue };
                            if captures.iter().any(|(_, t)| borrow(t).is_some()) {
                                continue;
                            }
                            let function = ident(names::closure_name(&f.name.name, k), span);
                            k += 1;
                            lifted.push(lift(c, function.clone(), family, &captures));
                            binding.init = family.construct(Target { function, captures });
                        }
                        _ => {}
                    }
                }
            }
            locals.insert(binding.name.name.clone(), binding.ty.clone());
        }
        if f.generics.is_none() {
            if let Some(e) = &mut body.tail {
                concurrent
                    .enclosing(&f.name.name, &mut lifted, diags)
                    .expression(e, &locals, &mut k, f.ret.as_ref());
            }
        }
    }
    file.items.extend(lifted);
    let mut generated = Vec::new();
    for it in &mut file.items {
        let ItemKind::TypeAlias(a) = &mut it.kind else { continue };
        let Some(family) = families.remove(&a.name.name).filter(|f| !f.targets.is_empty()) else {
            continue;
        };
        a.ty = type_path(&family.name);
        a.clauses.clear();
        family.emit(&mut generated, &reserved, coercions);
    }
    file.items.extend(generated);
}

/// Walk only value names in lexical order. A field, variant, type or method
/// sharing a local's spelling does not capture it. Leave unsupported scopes to
/// the normal closure diagnostic instead of lifting with a guessed environment.
struct Captures<'a> {
    enclosing: &'a BTreeMap<String, Option<Type>>,
    bound: Vec<String>,
    fields: Vec<(Ident, Type)>,
}

impl Captures<'_> {
    fn use_path(&mut self, p: &Path) -> Option<()> {
        if p.prefix.is_none() && !self.bound.contains(&p.name.name) && !self.fields.iter().any(|(x, _)| x.name == p.name.name) {
            if let Some(t) = self.enclosing.get(&p.name.name) {
                let t = t.as_ref()?;
                self.fields.push((p.name.clone(), t.clone()));
            }
        }
        Some(())
    }

    fn expr(&mut self, e: &Expr) -> Option<()> {
        use ExprKind as E;
        match &e.kind {
            E::Path(p) => self.use_path(p)?,
            E::Call(c) => {
                self.use_path(&c.callee)?;
                for a in &c.args {
                    self.expr(&a.expr)?;
                }
            }
            E::MethodCall(c) => {
                self.expr(&c.receiver)?;
                for a in &c.args {
                    self.expr(&a.expr)?;
                }
            }
            E::Array(xs) | E::Tuple(xs) => {
                for x in xs {
                    self.expr(x)?;
                }
            }
            E::StructLit(s) => {
                for f in &s.fields {
                    self.expr(&f.value)?;
                }
                if let Some(b) = &s.base {
                    self.expr(b)?;
                }
            }
            E::Field { base: x, .. }
            | E::TupleField { base: x, .. }
            | E::Cast { expr: x, .. }
            | E::Unary { operand: x, .. }
            | E::Paren(x)
            | E::Len(x)
            | E::Old(x)
            | E::OptionSome(x)
            | E::Try(x)
            | E::Deref(x)
            | E::View(x) => self.expr(x)?,
            E::Binary { lhs, rhs, .. } | E::Index { base: lhs, index: rhs } => {
                self.expr(lhs)?;
                self.expr(rhs)?;
            }
            E::Chain { first, rest } => {
                self.expr(first)?;
                for link in rest {
                    self.expr(&link.operand)?;
                }
            }
            E::Block(b) => self.block(b)?,
            E::If(i) => self.if_expr(i)?,
            E::Int(_)
            | E::IntBound { .. }
            | E::Bool(_)
            | E::Str(_)
            | E::ByteString(_)
            | E::Unit
            | E::OptionNone
            | E::Result
            | E::Unreachable => {}
            _ => return None,
        }
        Some(())
    }

    fn if_expr(&mut self, i: &IfExpr) -> Option<()> {
        if i.let_pattern.is_some() {
            return None;
        }
        self.expr(&i.cond)?;
        self.block(&i.then_block)?;
        match &i.else_branch {
            Some(Else::If(i)) => self.if_expr(i)?,
            Some(Else::Block(b)) => self.block(b)?,
            None => {}
        }
        Some(())
    }

    fn block(&mut self, b: &Block) -> Option<()> {
        let outer = self.bound.len();
        for s in &b.stmts {
            match &s.kind {
                StmtKind::Let(l) => {
                    self.expr(&l.init)?;
                    self.bound.push(l.name.name.clone());
                }
                StmtKind::Assign(a) => {
                    self.expr(&a.place)?;
                    self.expr(&a.value)?;
                }
                StmtKind::Expr(e) => self.expr(&e.expr)?,
                StmtKind::Return(Some(e)) => self.expr(e)?,
                StmtKind::Return(None) => {}
                StmtKind::Assert(a) if a.hint.is_none() => self.expr(&a.expr.expr)?,
                _ => return None,
            }
        }
        if let Some(e) = &b.tail {
            self.expr(e)?;
        }
        self.bound.truncate(outer);
        Some(())
    }
}

pub(crate) fn captures(c: &Closure, locals: &BTreeMap<String, Option<Type>>) -> Option<Vec<(Ident, Type)>> {
    let mut free = Captures {
        enclosing: locals,
        bound: c.params.iter().map(|p| p.name.name.clone()).collect(),
        fields: Vec::new(),
    };
    for clause in &c.clauses {
        match &clause.kind {
            ClauseKind::Requires(e) | ClauseKind::Ensures(e) => free.expr(&e.expr)?,
            ClauseKind::Uses(_) => {}
            _ => return None,
        }
    }
    free.expr(&c.body)?;
    Some(free.fields)
}

impl ItemCx<'_, '_> {
    pub(crate) fn dispatch_target(&mut self, c: &Call) -> Option<usize> {
        if !self.env.v02() || c.callee.prefix.is_some() || self.lookup(&c.callee.name.name).is_none() {
            return None;
        }
        let Ty::Enum(id) = self.exec_synth(&value(&c.callee.name))? else {
            return None;
        };
        let t = &self.env.types[self.env.user_type(id)?];
        if !t.name.starts_with("{fn#") {
            return None;
        }
        let Def::Fn(i) = self.env.lookup_local_ns(t.src.module, &format!("{}::call", t.name))? else {
            return None;
        };
        Some(i)
    }

    pub(crate) fn dispatch_call(&self, c: &Call) -> Call {
        let mut call = c.clone();
        call.args.insert(0, arg(value(&c.callee.name), Some(BorrowKind::Shared)));
        call
    }
}

/// Exact type comparison before call coercions. The receiver and capture
/// arguments are generated by this pass, not part of the exposed signature.
pub(crate) fn check_signatures(env: &mut Env) {
    for coercion in &env.loaded.coercions {
        let span = coercion.target.span;
        let Some(module) = env.loaded.modules.iter().position(|m| m.files.contains(&Some(span.file))) else {
            continue; // The loader reports modules with missing or orphan files.
        };
        let resolve = |name: &str| match env.lookup_local_ns(module, name) {
            Some(Def::Fn(i)) => env.fns[i].sig.done(),
            _ => None,
        };
        let Some((sig, actual)) = resolve(&coercion.dispatch).zip(resolve(&coercion.target.name)) else {
            env.diags.push(Diagnostic::error(
                codes::FN_COERCION_MISMATCH,
                span,
                "cannot resolve a concrete function for this coercion",
            ));
            continue;
        };
        let expected = &sig.params[1..];
        let compatible = actual.params.get(coercion.captures..).is_some_and(|args| {
            args.len() == expected.len()
                && args
                    .iter()
                    .zip(expected)
                    .all(|(a, b)| a.ty == b.ty && a.mode == b.mode && a.utf8 == b.utf8)
        });
        if !compatible || actual.ret != sig.ret || !actual.effects.iter().all(|e| sig.effects.contains(e)) {
            env.diags.push(Diagnostic::error(
                codes::FN_COERCION_MISMATCH,
                span,
                "the signature or effects do not match the function type",
            ));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::dispatch;
    use crate::{codes, lower_02};
    use makoto_core::{Program, TypeDef, TypeOrigin};

    fn checked(src: &str) -> Program {
        let p = lower_02(&[("src/main.mkt", src)]).expect("defunctionalisation");
        makoto_validate::validate(&p).expect("validated dispatch");
        p
    }

    fn refused(src: &str, code: &str) {
        let errors = lower_02(&[("src/main.mkt", src)]).expect_err("must reject");
        assert!(errors.iter().any(|d| d.code == code), "{errors:?}");
    }

    fn run(src: &str) -> u8 {
        let p = checked(src);
        let interp = makoto_interp::Interpreter::new(&p).unwrap();
        interp.run_entry(&mut vec![]).unwrap().exit_status.unwrap()
    }

    #[test]
    fn one_arm_per_coerced_function_at_first_use() {
        let src = "type Op = fn(x: u8) -> u8 ensures result > 0;
            fn one(x: u8) -> u8 ensures result == 1 { 1 }
            fn ident(x: u8) -> u8 { x }
            fn main() -> u8 {
                let a: Op = one;
                let b: Op = ident;
                let c: Op = ident;
                b(17)
            }";
        let p = checked(src);
        let d = p.fns.iter().find(|f| dispatch(&f.name.name)).unwrap();
        assert_eq!(d.ensures.len(), 1);
        let mut sites = vec![];
        crate::shimenawa::visit_calls(d, &mut |_, _, span| sites.push(span.lo as usize));
        assert_eq!(sites, ["one;", "ident;"].map(|s| src.find(s).unwrap()));
        assert!(p
            .types
            .iter()
            .any(|t| matches!(t, TypeDef::Enum(e) if e.origin == Some(TypeOrigin::FnType) && e.variants.len() == 2)));
        assert_eq!(run(src), 17);
    }

    #[test]
    fn captureless_and_captured_closures_reusable_by_borrow() {
        let src = "type Op = fn(x: u8) -> u8;
            fn main() -> u8 {
                let a: Op = move |x: u8| -> u8 requires x > 0 ensures result <= x { x - 1 };
                let offset: u8 = 5;
                let b: Op = move |x| x + offset;
                let first: u8 = b(10);
                let second: u8 = b(first);
                a(second)
            }";
        assert_eq!(run(src), 19);
        let p = checked(src);
        let a = p.fns.iter().find(|f| f.name.name == "main::{closure#0}").unwrap();
        assert_eq!((a.requires.len(), a.ensures.len()), (1, 1));
        let b = p.fns.iter().find(|f| f.name.name == "main::{closure#1}").unwrap();
        assert_eq!(b.ensures.len(), 1);
    }

    #[test]
    fn dispatch_preserves_call_graph_and_partial_edges() {
        refused(
            "type Op = fn(n: u8) -> u8;
            fn f(n: u8) -> u8 { let h: Op = g; h(n) }
            fn g(n: u8) -> u8 { f(n) }
            fn main() { let x: u8 = f(1); }",
            codes::FN_VALUE_CYCLE,
        );
        refused(
            "type Op = fn(n: u8) -> u8;
            partial fn spin(n: u8) -> u8 { n }
            fn main() { let h: Op = spin; let x: u8 = h(1); }",
            codes::PARTIAL_CALL_IN_TOTAL,
        );
    }

    #[test]
    fn a_function_value_is_owned_even_when_the_target_has_no_captures() {
        let src = "type Op = fn(x: u8) -> u8;
            fn ident(x: u8) -> u8 { x }
            fn apply(f: Op, x: u8) -> u8 { f(x) }
            fn main() -> u8 {
                let h: Op = ident;
                let first: u8 = apply(h, 8);
                h(first)
            }";
        let errors = crate::check_linked_package_as(
            crate::LanguageProfile::V0_2,
            &[("src/main.mkt", src.as_bytes())],
            &crate::Options::default(),
            &[],
        )
        .err()
        .expect("moving a function value consumes it");
        assert!(
            errors
                .iter()
                .any(|d| d.code == codes::USE_AFTER_MOVE && d.span.lo as usize == src.find("h(first)").unwrap()),
            "{errors:?}"
        );
    }

    #[test]
    fn escaping_or_mismatched_coercions_rejected() {
        refused(
            "type Op = fn(u8) -> u8; fn main() { let h: Op = |x| x; }",
            codes::ESCAPING_SCOPED_CLOSURE,
        );
        refused(
            "type Op = fn(u8) -> u8; fn main() { let h: Op = move |x: u32| -> u32 { x }; }",
            codes::FN_COERCION_MISMATCH,
        );
        refused(
            "type Op = fn(u8) -> u8; fn f(x: u8) -> u8 uses io { x } fn main() { let h: Op = f; }",
            codes::FN_COERCION_MISMATCH,
        );
        refused(
            "type Op = fn(u8) -> u8; fn f(x: u8) -> u8 { x } fn main() { let h: Op = f; let g: Op = Op::Target0; }",
            codes::UNKNOWN_MEMBER,
        );
    }
}
