//! Optional probe inputs from comparisons in a checked teacher. These
//! values suggest where to query. They supply neither labels nor code.

use makoto_core::{
    FnId, IntTy, LocalDecl, LocalId, Operand, Pattern, Program, Rvalue, Stmt, StmtKind, Ty, UnOp,
};
use std::collections::BTreeMap;

const VALUE_LIMIT: usize = 32;

/// Return distinct unsigned comparison values in executable body order.
/// Stay within the selected function. Contracts, examples, ghost statements
/// and the bodies of callees are outside this traversal.
pub(super) fn comparison_values(program: &Program, teacher: FnId) -> Vec<u64> {
    let Some(function) = program.fns.get(teacher.index()) else {
        return Vec::new();
    };
    let mut scan = Scan::new(&function.locals);
    if let Some(body) = &function.body {
        scan.block(body, 0);
    }
    scan.values
}

type Word = (u64, IntTy);

struct Scan<'a> {
    locals: &'a [LocalDecl],
    constants: BTreeMap<LocalId, Word>,
    values: Vec<u64>,
    remaining: usize,
}

impl<'a> Scan<'a> {
    fn new(locals: &'a [LocalDecl]) -> Self {
        Self {
            locals,
            constants: BTreeMap::new(),
            values: Vec::new(),
            remaining: 4096,
        }
    }

    fn add(&mut self, x: u64) {
        if self.values.len() < VALUE_LIMIT && !self.values.contains(&x) {
            self.values.push(x);
        }
    }

    fn operand(&self, arg: &Operand) -> Option<Word> {
        match arg {
            Operand::Const(c) => {
                let (value, ty) = c.as_int()?;
                if ty.signed() || ty.is_wide() {
                    return None;
                }
                Some((value.try_into().ok()?, ty))
            }
            Operand::Copy(id) => self.constants.get(id).copied(),
            Operand::Move(_) => None,
        }
    }

    // Lowering can introduce several temporaries between a literal and
    // the actual comparison. Keep only fully constant scalar operations.
    fn fold(&self, rv: &Rvalue) -> Option<Word> {
        match rv {
            Rvalue::Use(x) | Rvalue::Coerce(x) => self.operand(x),
            Rvalue::Load(p) if p.proj.is_empty() => self.constants.get(&p.local).copied(),
            Rvalue::Cast { arg, to, wrapping } if !to.signed() && !to.is_wide() => {
                let (x, _) = self.operand(arg)?;
                let y = makoto_interp::cast(x.into(), *to, *wrapping).ok()?;
                Some((y.try_into().ok()?, *to))
            }
            Rvalue::Unary {
                op: UnOp::BitNot,
                arg,
            } => {
                let (x, ty) = self.operand(arg)?;
                Some((makoto_interp::bitnot(ty, x.into()).try_into().ok()?, ty))
            }
            Rvalue::Binary { op, lhs, rhs } if !op.is_comparison() => {
                let (a, ty) = self.operand(lhs)?;
                let (b, _) = self.operand(rhs)?;
                let y = makoto_interp::arith(*op, ty, a.into(), b.into()).ok()?;
                Some((y.try_into().ok()?, ty))
            }
            _ => None,
        }
    }

    fn block(&mut self, statements: &[Stmt], depth: usize) {
        if depth >= 64 {
            return;
        }
        let mut bound = Vec::new();
        for stmt in statements {
            if self.remaining == 0 || self.values.len() == VALUE_LIMIT {
                break;
            }
            self.remaining -= 1;
            match &stmt.kind {
                StmtKind::Let { dst, .. }
                    if self.locals.get(dst.index()).is_some_and(|d| d.ghost) => {}
                StmtKind::Let {
                    rv: Rvalue::Binary { op, lhs, rhs },
                    ..
                } if op.is_comparison() => {
                    for operand in [lhs, rhs] {
                        if let Some((x, _)) = self.operand(operand) {
                            self.add(x);
                        }
                    }
                }
                StmtKind::Let { dst, rv }
                    if self.locals.get(dst.index()).is_some_and(|d| !d.mutable) =>
                {
                    if let Some(value) = self.fold(rv) {
                        self.constants.insert(*dst, value);
                        bound.push(*dst);
                    }
                }
                StmtKind::If {
                    then_block,
                    else_block,
                    ..
                } => {
                    self.block(then_block, depth + 1);
                    self.block(else_block, depth + 1);
                }
                StmtKind::While { head, body, .. } => {
                    self.block(head, depth + 1);
                    self.block(body, depth + 1);
                }
                StmtKind::Switch { scrutinee, arms } => {
                    let unsigned = match scrutinee {
                        Operand::Copy(id) => self.locals.get(id.index()).is_some_and(
                            |d| matches!(d.ty, Ty::Int(t) if !t.signed() && !t.is_wide()),
                        ),
                        _ => self.operand(scrutinee).is_some(),
                    };
                    for arm in arms {
                        if self.remaining == 0 || self.values.len() == VALUE_LIMIT {
                            break;
                        }
                        self.remaining -= 1;
                        if let (true, Pattern::Int(text)) = (unsigned, &arm.pattern) {
                            if let Ok(x) = text.parse() {
                                self.add(x);
                            }
                        }
                        self.block(&arm.body, depth + 1);
                    }
                }
                _ => {}
            }
        }
        // An expression temporary may be initialized separately in each
        // branch. Never reuse one branch's value in a sibling or at a join.
        for id in bound {
            self.constants.remove(&id);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use makoto_core::{BinOp, ConstVal, LocalOrigin, Site};
    use makoto_syntax::ast::Span;

    fn literal(x: u64) -> Operand {
        Operand::Const(ConstVal::int(x.into(), IntTy::U64))
    }

    fn stmt(kind: StmtKind) -> Stmt {
        Stmt {
            kind,
            site: Site(0),
            span: Span::DUMMY,
        }
    }

    fn compare(rhs: Operand) -> Stmt {
        stmt(StmtKind::Let {
            dst: LocalId(3),
            rv: Rvalue::Binary {
                op: BinOp::Eq,
                lhs: Operand::Copy(LocalId(0)),
                rhs,
            },
        })
    }

    #[test]
    fn nested_comparisons_follow_constants_and_ignore_return_literals() {
        let locals = vec![
            LocalDecl {
                origin: LocalOrigin::Temp(0),
                ty: Ty::Int(IntTy::U64),
                ghost: false,
                mutable: false,
                span: Span::DUMMY,
            };
            4
        ];
        let mut scan = Scan::new(&locals);
        scan.block(
            &[
                stmt(StmtKind::Let {
                    dst: LocalId(1),
                    rv: Rvalue::Use(literal(u64::MAX)),
                }),
                stmt(StmtKind::If {
                    cond: Operand::Copy(LocalId(3)),
                    then_block: vec![
                        stmt(StmtKind::Let {
                            dst: LocalId(2),
                            rv: Rvalue::Cast {
                                arg: Operand::Copy(LocalId(1)),
                                to: IntTy::U32,
                                wrapping: true,
                            },
                        }),
                        compare(Operand::Copy(LocalId(2))),
                        stmt(StmtKind::Return {
                            value: Some(literal(42)),
                        }),
                    ],
                    else_block: vec![compare(literal(u64::MAX)), compare(literal(u64::MAX))],
                }),
            ],
            0,
        );
        assert_eq!(scan.values, [u64::from(u32::MAX), u64::MAX]);
        assert!(scan.constants.is_empty());
    }

    #[test]
    fn comparison_values_are_bounded_in_first_occurrence_order() {
        let statements: Vec<_> = (0..128).rev().map(|n| compare(literal(n))).collect();
        let mut scan = Scan::new(&[]);
        scan.block(&statements, 0);
        assert_eq!(
            scan.values,
            (0..128).rev().take(VALUE_LIMIT).collect::<Vec<_>>()
        );
    }
}
