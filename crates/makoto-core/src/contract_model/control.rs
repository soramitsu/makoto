//! Extract acyclic scalar control flow from a validated executable closure.
//! Matching skeletons are necessary but never sufficient for equivalence.
//! The caller must also prove every pair of regions equivalent.

use super::{encode, model, scalar::inputs, Function, Ids, Slots};
use crate::{Block, ConstVal, FnId, LocalId, Operand, Program, Stmt, StmtKind, Ty};

pub struct ControlModel {
    pub skeleton: Vec<u8>,
    pub functions: Vec<ControlFunction>,
    /// Else blocks made into continuations after a terminal true arm.
    pub return_guards: usize,
}

pub struct ControlFunction {
    /// Includes every parameter and every slot used across a boundary.
    pub locals: Vec<Ty>,
    /// Corresponding to the markers in statement preorder.
    pub regions: Vec<ControlRegion>,
}

#[derive(PartialEq)]
pub struct ControlRegion {
    /// Slots used only within this region, numbered after external locals.
    pub private: Vec<Ty>,
    /// Scalar computations, branches and scalar returns only.
    pub body: Block,
}

/// Extract pure scalar fragments, including joins and early returns. Loop
/// headers, function calls, memory accesses, moves and effects remain
/// explicit in the skeleton even when a scalar condition guards them.
pub fn control_model(p: &Program, root: FnId) -> Option<ControlModel> {
    factor(model(p, root, "makoto.control-skeleton.v1")?)
}

pub(super) fn factor(mut m: super::Model) -> Option<ControlModel> {
    let mut ids = Ids::preserving(&m)?;
    let mut functions = vec![];
    let mut return_guards = 0;
    for f in &mut m.fns {
        flatten_guards(&mut f.body, &mut return_guards);
        functions.push(split(&mut ids, f)?);
    }
    Some(ControlModel {
        skeleton: encode(m)?,
        functions,
        return_guards,
    })
}

fn split(ids: &mut Ids, f: &mut Function) -> Option<ControlFunction> {
    let mut regions = vec![];
    partition(&mut f.body, &f.locals, &mut regions);
    let mut trace = Slots(
        (0..u32::try_from(f.locals.len()).ok()?)
            .map(|i| Some(LocalId(i)))
            .collect(),
        Some(Default::default()),
    );
    let mut owner = vec![None; f.locals.len()];
    let mut shared = vec![false; f.locals.len()];
    for p in &f.params {
        shared[p.local.index()] = true;
    }
    ids.block(&mut trace, &mut f.body)?;
    for id in trace.1.as_mut()?.drain(..) {
        shared[id.index()] = true;
    }
    for (i, region) in regions.iter_mut().enumerate() {
        ids.block(&mut trace, &mut region.body)?;
        for id in trace.1.as_mut()?.drain(..) {
            let j = id.index();
            if owner[j].replace(i).is_some_and(|k| k != i) {
                shared[j] = true;
            }
        }
    }

    // A slot private to one region cannot carry state across the boundary.
    // Every other slot is part of the interface in original declaration order.
    // A second pass with private slots disabled guards against missed uses.
    trace.1 = None;
    let mut locals = vec![];
    let mut private = vec![vec![]; regions.len()];
    for (i, ty) in f.locals.iter().enumerate() {
        // A source if whose arms both return can leave a never-initialized
        // result slot. No parameter, read, write, binding, or drop names it.
        if !shared[i] && owner[i].is_none() {
            trace.0[i] = None;
            continue;
        }
        if let Some(r) = owner[i].filter(|_| !shared[i]) {
            if !matches!(ty, Ty::Bool | Ty::Int(_)) {
                return None;
            }
            private[r].push((i, ty.clone()));
            trace.0[i] = None;
        } else {
            trace.0[i] = Some(LocalId(u32::try_from(locals.len()).ok()?));
            locals.push(ty.clone());
        }
    }
    for p in &mut f.params {
        trace.local(&mut p.local)?;
    }
    ids.block(&mut trace, &mut f.body)?;
    for (region, scratch) in regions.iter_mut().zip(private) {
        for (i, ty) in &scratch {
            let n = locals.len() + region.private.len();
            trace.0[*i] = Some(LocalId(u32::try_from(n).ok()?));
            region.private.push(ty.clone());
        }
        ids.block(&mut trace, &mut region.body)?;
        for (i, _) in scratch {
            trace.0[i] = None;
        }
    }
    f.locals = locals.clone();
    Some(ControlFunction { regions, locals })
}

// If the true arm ends in an explicit return, it cannot reach the
// continuation. Its else block executes exactly on the false edge. Move
// it there without changing evaluation order, calls, drops, or loop depth.
// Core uses function-wide slot identities, so no names can be captured.
fn flatten_guards(block: &mut Block, count: &mut usize) {
    for mut stmt in std::mem::take(block) {
        let mut continuation = vec![];
        match &mut stmt.kind {
            StmtKind::If {
                then_block,
                else_block,
                ..
            } => {
                flatten_guards(then_block, count);
                flatten_guards(else_block, count);
                if !else_block.is_empty()
                    && matches!(
                        then_block.last().map(|s| &s.kind),
                        Some(StmtKind::Return { .. })
                    )
                {
                    *count += 1;
                    continuation = std::mem::take(else_block);
                }
            }
            StmtKind::While { head, body, .. } => {
                flatten_guards(head, count);
                flatten_guards(body, count);
            }
            StmtKind::Switch { arms, .. } => {
                for arm in arms {
                    flatten_guards(&mut arm.body, count);
                }
            }
            _ => {}
        }
        block.push(stmt);
        block.append(&mut continuation);
    }
}

fn scalar(x: &Operand, locals: &[Ty]) -> bool {
    match x {
        Operand::Copy(id) => matches!(locals[id.index()], Ty::Int(_) | Ty::Bool),
        Operand::Const(ConstVal::Int { .. } | ConstVal::Bool(_)) => true,
        _ => false,
    }
}

fn eligible(stmt: &Stmt, locals: &[Ty], depth: usize) -> bool {
    match &stmt.kind {
        StmtKind::Let { dst, rv } => {
            matches!(locals[dst.index()], Ty::Int(_) | Ty::Bool) && inputs(rv, locals).is_some()
        }
        StmtKind::Return { value: Some(value) } => scalar(value, locals),
        StmtKind::If {
            cond,
            then_block,
            else_block,
        } => {
            depth < 32
                && scalar(cond, locals)
                && then_block
                    .iter()
                    .chain(else_block)
                    .all(|s| eligible(s, locals, depth + 1))
        }
        _ => false,
    }
}

fn partition(block: &mut Block, locals: &[Ty], regions: &mut Vec<ControlRegion>) {
    let mut active = false;
    for mut stmt in std::mem::take(block) {
        if eligible(&stmt, locals, 0) {
            if !active {
                // An if with a unit condition cannot occur in validated
                // Core. This is a unique marker, never executable code.
                block.push(Stmt {
                    kind: StmtKind::If {
                        cond: Operand::Const(ConstVal::Unit),
                        then_block: vec![],
                        else_block: vec![],
                    },
                    span: stmt.span,
                    site: stmt.site,
                });
                regions.push(ControlRegion {
                    private: vec![],
                    body: vec![],
                });
                active = true;
            }
            regions.last_mut().expect("active region").body.push(stmt);
            continue;
        }
        active = false;
        match &mut stmt.kind {
            StmtKind::If {
                then_block,
                else_block,
                ..
            } => {
                partition(then_block, locals, regions);
                partition(else_block, locals, regions);
            }
            StmtKind::While { head, body, .. } => {
                partition(head, locals, regions);
                partition(body, locals, regions);
            }
            StmtKind::Switch { arms, .. } => {
                for arm in arms {
                    partition(&mut arm.body, locals, regions);
                }
            }
            _ => {}
        }
        block.push(stmt);
    }
}
