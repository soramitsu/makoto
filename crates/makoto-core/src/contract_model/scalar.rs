//! Split the canonical executable closure into a control/effect skeleton
//! and straight-line scalar computations at specific sites. The skeleton
//! alone is deliberately NOT a contract model or an equivalence proof.

use super::{encode, model, Function, Ids, Slots};
use crate::{BinOp, Block, ConstVal, FnId, LocalId, Operand, Program, Rvalue, Stmt, StmtKind, Ty};
use std::collections::{BTreeMap, BTreeSet};

/// Compare the entire skeleton and each corresponding region. The skeleton
/// binds signatures, local types, effects, ordered instructions, calls, and
/// every region's position and live destinations, even in nested branches.
pub struct ScalarModel {
    pub skeleton: Vec<u8>,
    pub functions: Vec<ScalarFunction>,
}

pub struct ScalarFunction {
    /// External slots shared with the enclosing function. A region may
    /// also define private scratch slots numbered from `locals.len()`.
    pub locals: Vec<Ty>,
    /// In statement preorder, including loop heads.
    pub regions: Vec<ScalarRegion>,
}

/// Ordered scalar initializations (destination, type, expression).
/// Every external destination and every possible fault is observable.
pub type ScalarRegion = Vec<(LocalId, Ty, Rvalue)>;

/// Factor a validated executable closure. Eligibility is the same as
/// [`super::vector_model_bytes`]. No specification or witness can supply
/// expressions, mark scratch space, or determine region boundaries.
pub fn scalar_model(p: &Program, root: FnId) -> Option<ScalarModel> {
    let mut m = model(p, root, "makoto.scalar-skeleton.v1")?;
    // The tables are already canonical. Reuse the complete local-slot
    // visitor to compact private temporaries, keeping all other IDs fixed.
    let mut ids = Ids::preserving(&m)?;
    let mut functions = vec![];
    for f in &mut m.fns {
        // Private-slot removal is optional. A reference elsewhere in
        // the function invalidates the removal, never the reference.
        let (body, regions, locals) =
            split(&mut ids, f, true).or_else(|| split(&mut ids, f, false))?;
        f.body = body;
        f.locals = locals.clone();
        functions.push(ScalarFunction { locals, regions });
    }
    Some(ScalarModel {
        skeleton: encode(m)?,
        functions,
    })
}

fn split(
    ids: &mut Ids,
    f: &Function,
    compact: bool,
) -> Option<(Block, Vec<ScalarRegion>, Vec<Ty>)> {
    let mut body = f.body.clone();
    let mut types = f.locals.clone();
    if matches!(f.ret, Ty::Int(_) | Ty::Bool) {
        materialize_returns(&mut body, &f.ret, &mut types)?;
    }
    let mut regions = vec![];
    let mut hidden = BTreeMap::new();
    collect(&mut body, &types, compact, &mut regions, &mut hidden)?;
    let mut locals = vec![];
    let mut slots = Slots::default();
    for (i, ty) in types.iter().enumerate() {
        if hidden.contains_key(&LocalId(i as u32)) {
            slots.0.push(None);
        } else {
            slots.0.push(Some(LocalId(locals.len() as u32)));
            locals.push(ty.clone());
        }
    }
    // The numbering of parameter slots is part of the skeleton.
    for p in &f.params {
        if slots.0[p.local.index()] != Some(p.local) {
            return None;
        }
    }
    // This walks *every* remaining executable use, including places,
    // projections, switch bindings, call destinations and mutable loans.
    // An occurrence of a hidden slot makes the attempt fail.
    ids.block(&mut slots, &mut body)?;
    for (i, region) in regions.iter_mut().enumerate() {
        let mut private = vec![];
        for (dst, _, rv) in region {
            ids.rvalue(&mut slots, rv)?;
            if let Some(&owner) = hidden.get(dst) {
                if owner != i || slots.0[dst.index()].is_some() {
                    return None;
                }
                // A private slot becomes readable only after its unique
                // definition and only until the end of this region.
                let scratch = LocalId(u32::try_from(locals.len() + private.len()).ok()?);
                slots.0[dst.index()] = Some(scratch);
                private.push(*dst);
            }
            slots.local(dst)?;
        }
        for id in private {
            slots.0[id.index()] = None;
        }
    }
    Some((body, regions, locals))
}

// Make a scalar return an explicit region output, even when it is just
// a literal or a parameter. The fresh slot has one writer and one reader.
// No move, memory access or potentially failing operation is introduced.
fn materialize_returns(block: &mut Block, ty: &Ty, types: &mut Vec<Ty>) -> Option<()> {
    for mut stmt in std::mem::take(block) {
        match &mut stmt.kind {
            StmtKind::Return { value: Some(value) } => {
                let dst = LocalId(u32::try_from(types.len()).ok()?);
                types.push(ty.clone());
                let rv = Rvalue::Use(std::mem::replace(value, Operand::Copy(dst)));
                block.push(Stmt {
                    kind: StmtKind::Let { dst, rv },
                    site: stmt.site,
                    span: stmt.span,
                });
            }
            StmtKind::If {
                then_block,
                else_block,
                ..
            } => {
                materialize_returns(then_block, ty, types)?;
                materialize_returns(else_block, ty, types)?;
            }
            StmtKind::While { head, body, .. } => {
                materialize_returns(head, ty, types)?;
                materialize_returns(body, ty, types)?;
            }
            StmtKind::Switch { arms, .. } => {
                for arm in arms {
                    materialize_returns(&mut arm.body, ty, types)?;
                }
            }
            _ => {}
        }
        block.push(stmt);
    }
    Some(())
}

// No move, load, coercion, mutation, index, branch or call may cross a
// region boundary. Division, remainder and variable shifts stay literal.
pub(super) fn inputs<'a>(rv: &'a Rvalue, locals: &[Ty]) -> Option<Vec<&'a Operand>> {
    let args = match rv {
        Rvalue::Use(x) | Rvalue::Unary { arg: x, .. } | Rvalue::Cast { arg: x, .. } => vec![x],
        Rvalue::Binary { op, lhs, rhs, .. } => {
            if matches!(op, BinOp::Div | BinOp::Rem)
                || op.is_shift() && !matches!(rhs, Operand::Const(_))
            {
                return None;
            }
            vec![lhs, rhs]
        }
        _ => return None,
    };
    args.iter()
        .all(|arg| match arg {
            Operand::Copy(id) => matches!(locals.get(id.index()), Some(Ty::Int(_) | Ty::Bool)),
            Operand::Const(ConstVal::Int { .. } | ConstVal::Bool(_)) => true,
            _ => false,
        })
        .then_some(args)
}

fn collect(
    body: &mut Block,
    locals: &[Ty],
    compact: bool,
    regions: &mut Vec<ScalarRegion>,
    hidden: &mut BTreeMap<LocalId, usize>,
) -> Option<()> {
    let mut active = false;
    let mut defined = BTreeSet::new();
    for stmt in &mut *body {
        if let StmtKind::Let { dst, rv } = &mut stmt.kind {
            let ty = &locals[dst.index()];
            if matches!(ty, Ty::Int(_) | Ty::Bool) {
                if let Some(args) = inputs(rv, locals) {
                    if !active {
                        regions.push(vec![]);
                        defined.clear();
                        active = true;
                    }
                    if compact {
                        for arg in args {
                            if let Operand::Copy(id) = arg {
                                if defined.contains(id) {
                                    hidden.insert(*id, regions.len() - 1);
                                }
                            }
                        }
                    }
                    if !defined.insert(*dst) {
                        return None;
                    }
                    // None can only construct Option, never a valid bool or
                    // integer. Such a marker unambiguously anchors a scalar
                    // destination in the skeleton. Every run retains at
                    // least its final definition. Never execute a skeleton.
                    regions.last_mut()?.push((
                        *dst,
                        ty.clone(),
                        std::mem::replace(rv, Rvalue::None),
                    ));
                    continue;
                }
            }
        }
        active = false;
        let mut visit = |b: &mut Block| collect(b, locals, compact, regions, hidden);
        match &mut stmt.kind {
            StmtKind::If {
                then_block,
                else_block,
                ..
            } => {
                visit(then_block)?;
                visit(else_block)?;
            }
            StmtKind::While { head, body, .. } => {
                visit(head)?;
                visit(body)?;
            }
            StmtKind::Switch { arms, .. } => {
                for arm in arms {
                    visit(&mut arm.body)?;
                }
            }
            _ => {}
        }
    }
    body.retain(|stmt| {
        !matches!(
            stmt.kind, StmtKind::Let { dst, rv: Rvalue::None }
            if matches!(locals[dst.index()], Ty::Int(_) | Ty::Bool) && hidden.contains_key(&dst)
        )
    });
    Some(())
}
