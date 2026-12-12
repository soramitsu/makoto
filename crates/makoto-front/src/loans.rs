//! [0.2] Loans of elements, subslices and payloads, with path exclusion (ch. 01 §8.10), and
//! constant loans of string literals (ch. 01 §8.6).
//!
//! A borrowable place is a local, a reference parameter or an in-place binding, followed by
//! field selections, tuple fields, indexings and at most one final subslice. Two accesses to
//! one root in an argument list conflict by the table of ch. 01 §4.3 rule 4 unless their
//! paths are disjoint: different fields at the same depth are disjoint; two indexings, an
//! indexing and a subslice, or two subslices at the same depth are accepted here and left to
//! Ukehi's `disjoint` obligation; a path and its prefix overlap (`E0660` between two loans
//! one of which reaches below the root). An access whose path is not recorded (a whole-local
//! read, move or write) covers its whole root, so every whole-root conflict of rule 4 is
//! still refused, with its 0.1 code `E0652`. The 0.1 profile keeps its own check
//! (`exec.rs::check_loans`) unchanged.

mod refined;

pub(crate) use refined::check_component_contracts;
use crate::body::{Acc, Access, ItemCx, R};
use crate::codes;
use makoto_base::Span;
use makoto_core::*;
use makoto_syntax::ast::{self, BorrowKind, ExprKind};

/// Whether two paths of one root are disjoint (statically, or by Ukehi's `disjoint`
/// obligation for indexings and subslices at the same depth).
pub(crate) fn paths_disjoint(a: &[Proj], b: &[Proj]) -> bool {
    for (x, y) in a.iter().zip(b) {
        match (x, y) {
            (Proj::Field(i), Proj::Field(j)) if i != j => return true,
            (Proj::Variant(i), Proj::Variant(j)) if i != j => return true,
            (Proj::Index(i), Proj::Index(j)) if i == j => {}
            (Proj::Index(_) | Proj::Range(..), Proj::Index(_) | Proj::Range(..)) => return true,
            (p, q) if p == q => {}
            _ => return false,
        }
    }
    // One path is a prefix of the other.
    false
}

impl<'e, 'a> ItemCx<'e, 'a> {
    /// `&p` / `&mut p` at a reference parameter of referent type `formal` (0.2 profile).
    pub(crate) fn exec_borrow_02(&mut self, a: &ast::Arg, kind: BorrowKind, formal: &Ty) -> R<Arg> {
        let (base, sub) = match &a.expr.kind {
            ExprKind::Subslice { base, lo, hi } => (&**base, Some((lo.as_deref(), hi.as_deref()))),
            _ => (&a.expr, None),
        };
        if !self.is_place_expr(base) {
            self.err(
                codes::NOT_BORROWABLE,
                base.span,
                "only a local, a reference parameter or an in-place binding, followed by field selections, tuple fields, indexings and a final subslice, can be borrowed",
            );
            return Err(());
        }
        let Some((root, rspan)) = self.place_root(base) else { return Err(()) };
        if self.locals[root.index()].ghost {
            let n = self.local_name(root);
            self.err(codes::SPEC_IN_EXEC, rspan, format!("`{n}` is a ghost variable and cannot be lent"));
            return Err(());
        }
        if kind == BorrowKind::Mut && self.through_shared(base) {
            self.err(codes::WRITE_THROUGH_SHARED, a.span, "cannot borrow through Shared exclusively");
            return Err(());
        }
        if kind == BorrowKind::Mut && !self.place_writable(base) {
            let n = self.local_name(root);
            let why = match (self.base_alias(base), self.mode_of(root)) {
                (Some(_), _) => "this in-place binding is of a place that is not writable".to_string(),
                (None, Some(ParamMode::Ref)) => format!("`{n}` is a shared reference and can only be lent shared (`&{n}`)"),
                (None, Some(_)) => format!("`{n}` is a by-value parameter, an immutable binding; move it into a `let mut` to change it"),
                (None, None) => format!("`{n}` is not declared `let mut` and cannot be lent `&mut`"),
            };
            self.err(codes::BORROW_NOT_WRITABLE, a.span, why);
            return Err(());
        }
        let Some(mut px) = self.exec_place(base)? else { return Err(()) };
        if let Some((lo, hi)) = sub {
            let et = match &px.ty {
                Ty::Array(t, _) | Ty::Slice(t) | Ty::Vec(t) => (**t).clone(),
                other => {
                    let t = self.env.ty_str(other);
                    self.err(codes::NOT_SLICEABLE, a.expr.span, format!("a subslice of a place of type `{t}` (arrays and slices only)"));
                    return Err(());
                }
            };
            let usize_t = Ty::Int(IntTy::Usize);
            let before = self.log.len();
            let lo_op = match lo {
                Some(e) => match self.exec_operand_at(e, &usize_t)? {
                    Some(o) => o,
                    None => return Err(()),
                },
                None => Operand::Const(ConstVal::int(0, IntTy::Usize)),
            };
            let hi_op = match hi {
                Some(e) => match self.exec_operand_at(e, &usize_t)? {
                    Some(o) => o,
                    None => return Err(()),
                },
                None => {
                    let t = self.temp(usize_t.clone(), a.expr.span);
                    self.emit(StmtKind::Let { dst: t, rv: Rvalue::Len(px.place.clone()) }, a.expr.span);
                    Operand::Copy(t)
                }
            };
            self.index_reads.extend(before..self.log.len());
            let lo_dst = self.temp(usize_t.clone(), a.expr.span);
            let hi_dst = self.temp(usize_t, a.expr.span);
            self.emit(StmtKind::RangeCheck { place: px.place.clone(), lo: lo_op, hi: hi_op, lo_dst, hi_dst }, a.expr.span);
            px.place.proj.push(Proj::Range(lo_dst, hi_dst));
            px.ty = Ty::Slice(Box::new(et));
        }
        let t = px.ty.clone();
        let array_to_slice = matches!((&t, formal), (Ty::Array(x, _) | Ty::Vec(x), Ty::Slice(y)) if x == y);
        let mut ok = t == *formal || array_to_slice;
        if !ok && kind == BorrowKind::Shared {
            let chain = self.env.refinement_chain(&t);
            ok = chain.iter().skip(1).any(|c| c == formal);
        }
        if !ok {
            let (x, y) = (self.env.ty_str(&t), self.env.ty_str(formal));
            let why = if kind == BorrowKind::Mut { " (a `&mut` referent must have exactly the parameter's referent type, refinements included)" } else { "" };
            self.err(codes::LOAN_TYPE, a.span, format!("a place of type `{x}` is lent where the referent type is `{y}`{why}"));
            return Err(());
        }
        let acc = if kind == BorrowKind::Mut { Acc::Mut } else { Acc::Shared };
        self.paths.insert(self.log.len(), px.place.proj.clone());
        self.log.push(Access { root, kind: acc, span: a.span });
        Ok(if kind == BorrowKind::Mut { Arg::Mut(px.place) } else { Arg::Shared(px.place) })
    }

    /// Path exclusion over one argument list (0.2 profile): the 0.1 table, except that two
    /// accesses with disjoint paths do not conflict.
    pub(crate) fn check_loans_02(&mut self, start: usize, span: Span, ghosts: &[(std::ops::Range<usize>, String)]) -> R<()> {
        let accesses: Vec<Access> = self.log[start..].to_vec();
        let path = |this: &Self, i: usize| this.paths.get(&(start + i)).cloned().unwrap_or_default();
        let ghost_param = |i: usize| ghosts.iter().find(|(r, _)| r.contains(&(start + i))).map(|(_, n)| n.clone());
        let mut reported = std::collections::BTreeSet::new();
        let mut ok = true;
        for (i, a) in accesses.iter().enumerate() {
            if !matches!(a.kind, Acc::Shared | Acc::Ghost | Acc::Mut | Acc::Move) {
                continue;
            }
            for (j, b) in accesses.iter().enumerate() {
                if i == j || a.root != b.root {
                    continue;
                }
                // A read inside an index or bound happens before every loan of the list.
                if b.kind == Acc::Read && self.index_reads.contains(&(start + j)) {
                    continue;
                }
                let conflict = match a.kind {
                    Acc::Shared | Acc::Ghost => matches!(b.kind, Acc::Write | Acc::Move | Acc::Mut),
                    _ => true,
                };
                if !conflict || paths_disjoint(&path(self, i), &path(self, j)) {
                    continue;
                }
                if reported.insert(a.root) {
                    // Two loans of which one reaches below the root overlap on a path
                    // (`E0660`); every other conflict is the 0.1 one (`E0652`).
                    let loans = matches!(a.kind, Acc::Shared | Acc::Mut) && matches!(b.kind, Acc::Shared | Acc::Mut);
                    let deep = !path(self, i).is_empty() || !path(self, j).is_empty();
                    let code = if loans && deep { codes::PATH_LOAN_CONFLICT } else { codes::LOAN_CONFLICT };
                    let n = self.local_name(a.root);
                    let what = match a.kind {
                        Acc::Shared => "lent shared".to_string(),
                        Acc::Mut => "lent `&mut`".to_string(),
                        Acc::Ghost => match ghost_param(i) {
                            Some(g) => format!("read by the ghost argument for `{g}` (evaluated at call entry, after every value argument)"),
                            None => "read by a ghost argument (evaluated at call entry, after every value argument)".to_string(),
                        },
                        _ => "moved".to_string(),
                    };
                    let other = match b.kind {
                        Acc::Read => "read",
                        Acc::Move => "moved",
                        Acc::Write => "assigned",
                        Acc::Shared => "lent shared",
                        Acc::Mut => "lent `&mut`",
                        Acc::Ghost => "read by a ghost argument",
                    };
                    self.env.push_diag(
                        makoto_base::Diagnostic::error(
                            code,
                            a.span,
                            format!("`{n}` is {what} here and also {other} on an overlapping path in the same argument list (ch. 01 §8.10)"),
                        )
                        .with_label(b.span, format!("`{n}` {other} here"))
                        .with_label(span, "in this call"),
                    );
                    ok = false;
                }
            }
        }
        if ok {
            Ok(())
        } else {
            Err(())
        }
    }

    /// Use the existing declaration, preserving module visibility and local shadowing.
    pub(crate) fn str_constant(&mut self, e: &ast::Expr) -> Option<usize> {
        let ExprKind::Path(p) = &e.kind else { return None };
        if p.prefix.is_none() && self.lookup(&p.name.name).is_some() {
            return None;
        }
        self.env.quiet += 1;
        let def = self.resolve_value(p);
        self.env.quiet -= 1;
        let crate::body::ValueDef::Const(i) = def.ok()? else { return None };
        matches!(self.env.consts[i].c.ty.kind, ast::TypeKind::Str).then_some(i)
    }

    /// Ordinary array constants may be explicitly borrowed as read-only
    /// bytes. Local bindings take precedence, as for every executable path.
    pub(crate) fn byte_constant(&mut self, e: &ast::Expr, formal: &Ty) -> Option<usize> {
        let ExprKind::Path(p) = &e.kind else { return None };
        if p.prefix.is_none() && self.lookup(&p.name.name).is_some() {
            return None;
        }
        self.env.quiet += 1;
        let def = self.resolve_value(p);
        self.env.quiet -= 1;
        let crate::body::ValueDef::Const(i) = def.ok()? else { return None };
        let (ty, _) = self.env.force_const(i, p.span).ok()?;
        match (&ty, formal) {
            (Ty::Array(elem, _), Ty::Slice(t)) if **elem == Ty::Int(IntTy::U8) && elem == t => Some(i),
            (Ty::Array(elem, _), _) if **elem == Ty::Int(IntTy::U8) && &ty == formal => Some(i),
            _ => None,
        }
    }

    /// Preserve the refinement of a whole shared str loan. A subslice may split a
    /// multibyte scalar. Never infer UTF-8 from the erased byte carrier alone.
    pub(crate) fn require_utf8(&mut self, e: &ast::Expr) -> R<()> {
        let proven = match &e.kind {
            ExprKind::Str(s) | ExprKind::ByteString(s) => std::str::from_utf8(&s.bytes).is_ok(),
            ExprKind::Paren(inner) => return self.require_utf8(inner),
            ExprKind::Path(_) if self.str_constant(e).is_some() => true,
            ExprKind::Path(p) if p.prefix.is_none() => matches!(
                self.lookup(&p.name.name), Some(crate::body::Var::Local(l)) if self.utf8_params.contains(l)
            ),
            _ => false,
        };
        if !proven {
            self.err(codes::LOAN_TYPE, e.span, "expected valid UTF-8 at a str parameter");
            return Err(());
        }
        Ok(())
    }

    /// A string or byte-string literal at a shared reference parameter: a loan of the package
    /// constant holding its bytes (`Arg::Const`), one constant per distinct literal.
    pub(crate) fn const_loan(&mut self, e: &ast::Expr, formal: &Ty) -> R<Arg> {
        let bytes = match &e.kind {
            ExprKind::Str(s) => s.bytes.clone(),
            ExprKind::ByteString(s) => s.bytes.clone(),
            _ => return Err(()),
        };
        let n = bytes.len() as u32;
        let u8t = Ty::Int(IntTy::U8);
        let ok = match formal {
            Ty::Slice(t) => **t == u8t,
            Ty::Array(t, m) => **t == u8t && *m == n,
            _ => false,
        };
        if !ok {
            let f = self.env.ty_str(formal);
            self.err(codes::LOAN_TYPE, e.span, format!("a string literal is lent as `[u8; {n}]`, where the referent type is `{f}`"));
            return Err(());
        }
        Ok(Arg::Const(self.env.literal_const(bytes)))
    }
}
