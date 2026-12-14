//! A sufficient condition on validated Core. Analyse normal returns assuming
//! every reached vector reservation succeeds, including those in callees.
//! A reservation may also fail at a size limit, before calling the allocator.

use makoto_core::*;
use std::collections::BTreeMap;

/// Only the outer discriminant is known. An Ok payload may itself be an Err.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Fact {
    Unknown,
    Bool(bool),
    Ok,
}

fn operand(locals: &[Fact], op: &Operand) -> Fact {
    match op {
        Operand::Copy(id) | Operand::Move(id) => locals[id.index()],
        Operand::Const(ConstVal::Bool(b)) => Fact::Bool(*b),
        Operand::Const(_) => Fact::Unknown,
    }
}

fn result_type(program: &Program, ty: &Ty) -> bool {
    let Ty::Enum(id) = ty else { return false };
    matches!(program.ty(*id), TypeDef::Enum(e)
        if e.origin == Some(TypeOrigin::Instance) && e.variants == ["Ok", "Err"])
}

pub(crate) fn always_ok_when_allocations_succeed(program: &Program, root: FnId) -> bool {
    Analysis { program, summaries: BTreeMap::new(), budget: 1_000_000 }.function(root, 0)
}

struct Analysis<'a> {
    program: &'a Program,
    summaries: BTreeMap<FnId, bool>,
    budget: usize,
}

impl Analysis<'_> {
    fn function(&mut self, id: FnId, depth: usize) -> bool {
        if let Some(&proved) = self.summaries.get(&id) {
            return proved;
        }
        let f = self.program.func(id);
        let Some(body) = &f.body else { return false };
        if f.partial || !result_type(self.program, &f.ret) || f.locals.len() > self.budget {
            return false;
        }
        // Never use a recursive assumption. Summaries hold for arbitrary inputs.
        self.summaries.insert(id, false);
        let locals = vec![Fact::Unknown; f.locals.len()];
        let proved = matches!(self.block(body, locals, depth), Ok(None));
        self.summaries.insert(id, proved);
        proved
    }

    /// None means every path returned Ok. Only facts common to all paths
    /// that fall through can be used after a branch. Err means unproved.
    fn block(&mut self, body: &Block, mut locals: Vec<Fact>, depth: usize) -> Result<Option<Vec<Fact>>, ()> {
        if depth > 64 {
            return Err(());
        }
        // Bound both traversal and the cost of forking and joining local facts.
        self.budget = self.budget.checked_sub(body.len() + locals.len() + 1).ok_or(())?;
        for stmt in body {
            match &stmt.kind {
                StmtKind::Let { dst, rv } => {
                    locals[dst.index()] = match rv {
                        Rvalue::Use(op) => operand(&locals, op),
                        Rvalue::Unary { op: UnOp::Not, arg } => match operand(&locals, arg) {
                            Fact::Bool(b) => Fact::Bool(!b),
                            _ => Fact::Unknown,
                        },
                        Rvalue::Variant { ty, index: 0, .. } if result_type(self.program, &Ty::Enum(*ty)) => Fact::Ok,
                        _ => Fact::Unknown,
                    };
                }
                StmtKind::Call { callee: Callee::Fn(id), dst, args, .. } => {
                    for arg in args {
                        if let Arg::Mut(p) = arg {
                            locals[p.local.index()] = Fact::Unknown;
                        }
                    }
                    if let Some(dst) = dst {
                        locals[dst.index()] = match self.program.func(*id).intrinsic {
                            Some(Intrinsic::Heap(HeapOp::VecTryReserve)) => Fact::Bool(true),
                            None if self.function(*id, depth + 1) => Fact::Ok,
                            _ => Fact::Unknown,
                        };
                    }
                }
                StmtKind::Assign { place, .. } | StmtKind::Drop { place } => {
                    locals[place.local.index()] = Fact::Unknown;
                }
                StmtKind::If { cond, then_block, else_block } => {
                    let paths = match operand(&locals, cond) {
                        Fact::Bool(b) => self.block(if b { then_block } else { else_block }, locals, depth + 1)?,
                        _ => join(
                            self.block(then_block, locals.clone(), depth + 1)?,
                            self.block(else_block, locals, depth + 1)?,
                        ),
                    };
                    let Some(next) = paths else { return Ok(None) };
                    locals = next;
                }
                StmtKind::Switch { scrutinee, arms } => {
                    let known_ok = operand(&locals, scrutinee) == Fact::Ok;
                    let mut paths = None;
                    for arm in arms {
                        // A successful Result cannot take the error exit of `?`.
                        if known_ok && matches!(arm.pattern, Pattern::Bind { variant: 1, .. } | Pattern::Variant(1)) {
                            continue;
                        }
                        let mut branch = locals.clone();
                        match &arm.pattern {
                            Pattern::Bind { binds, .. } => {
                                for id in binds.iter().flatten() {
                                    branch[id.index()] = Fact::Unknown;
                                }
                            }
                            Pattern::Some(Some(id)) => branch[id.index()] = Fact::Unknown,
                            _ => {}
                        }
                        paths = join(paths, self.block(&arm.body, branch, depth + 1)?);
                    }
                    let Some(next) = paths else { return Ok(None) };
                    locals = next;
                }
                StmtKind::Return { value: Some(op) } if operand(&locals, op) == Fact::Ok => return Ok(None),
                StmtKind::Ghost(_)
                | StmtKind::VariantCheck { .. }
                | StmtKind::BoundsCheck { .. }
                | StmtKind::RangeCheck { .. } => {}
                _ => return Err(()),
            }
        }
        Ok(Some(locals))
    }
}

fn join(left: Option<Vec<Fact>>, right: Option<Vec<Fact>>) -> Option<Vec<Fact>> {
    let Some(mut left) = left else { return right };
    if let Some(right) = right {
        for (fact, other) in left.iter_mut().zip(right) {
            if *fact != other {
                *fact = Fact::Unknown;
            }
        }
    }
    Some(left)
}
