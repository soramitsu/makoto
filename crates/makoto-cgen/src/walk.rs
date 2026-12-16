//! Pre-order traversal of executable blocks for release code-generation analyses.
use makoto_core::*;

/// The second argument contains the remaining siblings in the current block.
pub(crate) fn walk(
    block: &[Stmt],
    visit: &mut impl FnMut(&Stmt, &[Stmt]) -> Option<()>,
) -> Option<()> {
    walk_block(block, false, &mut |s, tail, _| visit(s, tail))
}

/// Retain the loop context through branches. The loop head can execute
/// even when the body never runs, so only the body starts a new context.
pub(crate) fn walk_block(
    block: &[Stmt],
    in_loop: bool,
    visit: &mut impl FnMut(&Stmt, &[Stmt], bool) -> Option<()>,
) -> Option<()> {
    for (i, s) in block.iter().enumerate() {
        visit(s, &block[i + 1..], in_loop)?;
        match &s.kind {
            StmtKind::If {
                then_block,
                else_block,
                ..
            } => {
                walk_block(then_block, in_loop, visit)?;
                walk_block(else_block, in_loop, visit)?;
            }
            StmtKind::Switch { arms, .. } => {
                for arm in arms {
                    walk_block(&arm.body, in_loop, visit)?;
                }
            }
            StmtKind::While { head, body, .. } => {
                walk_block(head, in_loop, visit)?;
                walk_block(body, true, visit)?;
            }
            _ => {}
        }
    }
    Some(())
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum LocalUse {
    Value,
    Subscript,
}

pub(crate) fn operand(op: &Operand, read: &mut impl FnMut(LocalId, LocalUse)) {
    if let Operand::Copy(id) | Operand::Move(id) = op {
        read(*id, LocalUse::Value);
    }
}

fn place(p: &Place, read: &mut impl FnMut(LocalId, LocalUse)) {
    read(p.local, LocalUse::Value);
    for proj in &p.proj {
        match proj {
            Proj::Index(id) => read(*id, LocalUse::Subscript),
            Proj::Range(lo, hi) => {
                read(*lo, LocalUse::Subscript);
                read(*hi, LocalUse::Subscript);
            }
            Proj::Field(_) | Proj::Deref | Proj::Variant(_) => {}
        }
    }
}

/// Report executable uses of local slots, including the root of a loan or store.
/// Subscript projections are distinguished from uses of the stored value itself.
pub(crate) fn inputs(stmt: &Stmt, mut read: impl FnMut(LocalId, LocalUse)) {
    match &stmt.kind {
        StmtKind::Let { rv, .. } => match rv {
            Rvalue::Use(a)
            | Rvalue::Coerce(a)
            | Rvalue::Unary { arg: a, .. }
            | Rvalue::Cast { arg: a, .. }
            | Rvalue::Some(a)
            | Rvalue::Repeat { elem: a, .. } => operand(a, &mut read),
            Rvalue::Binary { lhs, rhs, .. } => {
                operand(lhs, &mut read);
                operand(rhs, &mut read);
            }
            Rvalue::Load(p) | Rvalue::Len(p) => place(p, &mut read),
            Rvalue::Struct { fields, .. } | Rvalue::Array(fields) => {
                for f in fields {
                    operand(f, &mut read);
                }
            }
            Rvalue::None => {}
            // [0.2] Emission refuses these; the uses are still exact.
            Rvalue::Variant { fields, .. } => {
                for f in fields {
                    operand(f, &mut read);
                }
            }
            Rvalue::Tag(p) => place(p, &mut read),
            Rvalue::Unbox(a) | Rvalue::Unpack(a) => operand(a, &mut read),
        },
        StmtKind::BoundsCheck {
            index, place: p, ..
        }
        | StmtKind::Assign {
            src: index,
            place: p,
        } => {
            operand(index, &mut read);
            place(p, &mut read);
        }
        StmtKind::Call { args, .. } => {
            for arg in args {
                match arg {
                    Arg::Value(a) => operand(a, &mut read),
                    Arg::Mut(p) | Arg::Shared(p) => place(p, &mut read),
                    Arg::Scratch(_) | Arg::Const(_) => {}
                }
            }
        }
        StmtKind::If { cond, .. }
        | StmtKind::While { cond, .. }
        | StmtKind::Switch {
            scrutinee: cond, ..
        }
        | StmtKind::Return { value: Some(cond) } => operand(cond, &mut read),
        StmtKind::Ghost(_) | StmtKind::Return { value: None } | StmtKind::Unreachable => {}
        // [0.2] Emission refuses these; the uses are still exact.
        StmtKind::Break { .. } | StmtKind::Continue { .. } => {}
        StmtKind::VariantCheck { place: p, .. } | StmtKind::Drop { place: p } => place(p, &mut read),
        StmtKind::RangeCheck { place: p, lo, hi, .. } => {
            place(p, &mut read);
            operand(lo, &mut read);
            operand(hi, &mut read);
        }
        StmtKind::Spawn { args, .. } => {
            for a in args {
                operand(a, &mut read);
            }
        }
        StmtKind::WithLock { mutex, args, .. } => {
            place(mutex, &mut read);
            for arg in args {
                match arg {
                    Arg::Value(a) => operand(a, &mut read),
                    Arg::Mut(p) | Arg::Shared(p) => place(p, &mut read),
                    Arg::Scratch(_) | Arg::Const(_) => {}
                }
            }
        }
    }
}
