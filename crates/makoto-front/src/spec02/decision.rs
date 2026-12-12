//! Specialize the exhaustive pattern matrix in source order. The columns
//! are bound values or projections of them. Only the selected constructor's
//! branch can refer to its payloads, and only a winning row binds user names.

use super::*;
use crate::patterns::{ctor_tys, ctors_for, shape, specialize, Ctor, Shape};
use num_bigint::BigInt;

pub(super) fn needs_tree(p: &Pt) -> bool {
    match p {
        Pt::Variant { fields, .. } => fields.iter().any(|p| !p.irrefutable() || matches!(p, Pt::Or(_))),
        Pt::Range(..) | Pt::Or(_) | Pt::Fields(_) => true,
        _ => false,
    }
}

#[derive(Clone)]
struct Row {
    arm: usize,
    patterns: Vec<Pt>,
    // A later arm may bind the entire value tested by an earlier arm.
    captures: Vec<(Spec, Pt)>,
}

impl Row {
    fn expand(&self, head: &Pt, out: &mut Vec<Row>) {
        if let Pt::Or(alts) = head {
            for alt in alts {
                self.expand(alt, out);
            }
        } else {
            let mut row = self.clone();
            row.patterns[0] = head.clone();
            out.push(row);
        }
    }

    fn case(&self, value: &Spec, ctor: &Ctor, arity: usize) -> Option<Row> {
        let patterns = specialize(&self.patterns, ctor, arity)?;
        let mut captures = self.captures.clone();
        if let p @ Pt::Bind { .. } = &self.patterns[0] {
            captures.push((value.clone(), p.clone()));
        }
        Some(Row {
            arm: self.arm,
            patterns,
            captures,
        })
    }
}

struct Decision<'a> {
    expr: &'a ast::MatchExpr,
    ty: &'a Ty,
    span: Span,
    mode: SMode,
    remaining: usize,
}

pub(super) fn lower(
    cx: &mut ItemCx,
    expr: &ast::MatchExpr,
    patterns: Vec<Pt>,
    scrutinee: Spec,
    ty: &Ty,
    span: Span,
    mode: SMode,
) -> R<Spec> {
    let rows = patterns
        .into_iter()
        .enumerate()
        .map(|(arm, p)| Row {
            arm,
            patterns: vec![p],
            captures: Vec::new(),
        })
        .collect();
    // A decision tree may duplicate fallback arms. Bound the expansion and
    // refuse it entirely on exhaustion, without dropping any pattern.
    Decision {
        expr,
        ty,
        span,
        mode,
        remaining: 16384,
    }
    .tree(cx, vec![scrutinee], rows, 0)
}

impl Decision<'_> {
    fn leaf(&self, cx: &mut ItemCx, row: &Row, values: &[Spec]) -> R<Spec> {
        let arm = &self.expr.arms[row.arm];
        let mut bindings = Vec::new();
        let mark = cx.scope_mark();
        let result = (|| {
            for (v, p) in row
                .captures
                .iter()
                .map(|(v, p)| (v, p))
                .chain(values.iter().zip(&row.patterns))
            {
                if p.binds() {
                    cx.destructure(v.clone(), p, &mut bindings, arm.pattern.span)?;
                }
            }
            let body = cx.spec_at(&arm.body, self.ty, self.mode)?;
            Ok(wrap_lets(bindings, body))
        })();
        cx.scope_reset(mark);
        result
    }

    fn tree(
        &mut self,
        cx: &mut ItemCx,
        mut values: Vec<Spec>,
        rows: Vec<Row>,
        depth: usize,
    ) -> R<Spec> {
        let span = self.span;
        let Some(first) = rows.first() else {
            cx.err(
                codes::NON_EXHAUSTIVE_PATTERNS,
                span,
                "an uncovered case in a specification match",
            );
            return Err(());
        };
        if depth > 64 || self.remaining == 0 {
            cx.err(
                codes::BAD_PATTERN,
                span,
                "specification match exceeds the decision tree limit",
            );
            return Err(());
        }
        self.remaining -= 1;
        let Some(i) = first.patterns.iter().position(|p| !p.irrefutable()) else {
            return self.leaf(cx, first, &values);
        };
        values.swap(0, i);
        let value = &values[0];
        let mut expanded = Vec::new();
        for mut row in rows {
            row.patterns.swap(0, i);
            row.expand(&row.patterns[0], &mut expanded);
        }
        let heads: Vec<_> = expanded.iter().map(|r| &r.patterns[0]).collect();
        let mut sh = shape(cx.env, &value.ty);
        let base = cx.env.strip(&value.ty);
        // Mathematical integers have no machine bounds. Include a segment
        // outside each finite endpoint, even at the pattern parser's limit.
        if let Shape::Int(lo, hi) = &mut sh {
            if base == Ty::MathInt {
                *lo -= 1;
            }
            if matches!(base, Ty::MathInt | Ty::MathNat) {
                *hi += 1;
            }
        }
        let mut arms = Vec::new();
        let mut intervals = Vec::new();
        for ctor in ctors_for(&sh, &heads, None) {
            let fields = ctor_tys(&sh, &ctor);
            let rows = expanded
                .iter()
                .filter_map(|r| r.case(value, &ctor, fields.len()))
                .collect();
            let mut next = Vec::new();
            let mut binders = Vec::new();
            for (k, t) in fields.into_iter().enumerate() {
                let field = if ctor == Ctor::Single {
                    SpecKind::Field(Box::new(value.clone()), k as u32)
                } else {
                    let b = cx.binder("payload", t.clone());
                    let v = SpecKind::Bound(b.id);
                    binders.push(Some(b));
                    v
                };
                next.push(sp(field, t, span));
            }
            next.extend_from_slice(&values[1..]);
            let body = self.tree(cx, next, rows, depth + 1)?;
            let pattern = match ctor {
                Ctor::Single => return Ok(body),
                Ctor::Range(_, hi) => {
                    intervals.push((hi, body));
                    continue;
                }
                Ctor::Bool(b) => SpecPattern::Bool(b),
                Ctor::Variant(k) => match base {
                    Ty::Option(_) if k == 0 => SpecPattern::None,
                    Ty::Option(_) => SpecPattern::Some(binders.pop().flatten()),
                    Ty::Enum(id) if !cx.env.enum_has_payloads(id) => SpecPattern::Variant(k),
                    _ => SpecPattern::Bind {
                        variant: k,
                        binders,
                    },
                },
            };
            arms.push(SpecArm { pattern, body });
        }
        if !intervals.is_empty() {
            let x = cx.lift(value.clone(), span)?;
            return Ok(self.interval_tree(&x, intervals));
        }
        if arms.is_empty() {
            cx.err(
                codes::BAD_PATTERN,
                span,
                "cannot decompose this specification pattern",
            );
            return Err(());
        }
        Ok(sp(
            SpecKind::Match(Box::new(value.clone()), arms),
            self.ty.clone(),
            span,
        ))
    }

    /// The exhaustive, ordered intervals are disjoint. A cut at the last
    /// upper bound of the lower half therefore selects exactly one leaf.
    fn interval_tree(&self, x: &Spec, mut cells: Vec<(BigInt, Spec)>) -> Spec {
        if cells.len() == 1 {
            return cells.pop().unwrap().1;
        }
        let right = cells.split_off(cells.len() / 2);
        let bound = sp(
            SpecKind::Int(cells.last().unwrap().0.to_string()),
            Ty::MathInt,
            self.span,
        );
        let test = sp(
            SpecKind::Binary(SpecBinOp::Le, Box::new(x.clone()), Box::new(bound)),
            Ty::Bool,
            self.span,
        );
        let then = self.interval_tree(x, cells);
        let otherwise = self.interval_tree(x, right);
        sp(
            SpecKind::If(Box::new(test), Box::new(then), Box::new(otherwise)),
            self.ty.clone(),
            self.span,
        )
    }
}
