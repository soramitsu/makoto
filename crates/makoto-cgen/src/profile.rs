//! [0.2] Whether a program uses any construct of the services profile (`kotowari/03-core.md`
//! §6). A program that uses none is emitted by exactly the 0.1 paths, byte for byte. A
//! program that uses one retains the 0.2 runtime conventions. A loop with only 0.1 shapes
//! remains eligible for the release loop rewrites, whatever surrounds it.
use crate::walk;
use makoto_core::*;

pub(crate) fn uses_02(program: &Program) -> bool {
    program.types.iter().any(type_02)
        || program.consts.iter().any(|c| ty_02(&c.ty))
        || program.fns.iter().any(func_02)
}

/// Whether some executable function needs the task scheduler: the `thread` effect.
pub(crate) fn uses_thread(program: &Program) -> bool {
    program.fns.iter().any(|f| f.body.is_some() && f.effects.contains(&Effect::Thread))
}

fn ty_02(ty: &Ty) -> bool {
    ty.mentions_02()
}

fn type_02(def: &TypeDef) -> bool {
    match def {
        TypeDef::Struct(s) => s.linear || s.origin.is_some() || s.fields.iter().any(|f| ty_02(&f.ty)),
        TypeDef::Enum(e) => e.has_payloads() || e.origin.is_some(),
        TypeDef::Refine(r) => ty_02(&r.base) || !matches!(r.base, Ty::Bool | Ty::Int(_) | Ty::Enum(_) | Ty::Refined(_)),
    }
}

pub(crate) fn func_02(f: &Func) -> bool {
    f.partial
        || f.clear_registers
        || f.effects.iter().any(|e| e.is_02())
        || f.intrinsic.is_some_and(Intrinsic::is_02)
        || ty_02(&f.ret)
        || f.locals.iter().any(|l| !l.ghost && ty_02(&l.ty))
        || f.body.as_deref().is_some_and(block_02)
}

/// Whether a loop has only 0.1 statements and every value it names has a 0.1 type.
/// The function and the program can use 0.2 constructs elsewhere.
pub(crate) fn plain_loop(p: &Program, f: &Func, head: &[Stmt], body: &[Stmt]) -> bool {
    if f.partial || f.clear_registers || block_02(head) || block_02(body) {
        return false;
    }
    let plain = |id: LocalId| f.locals.get(id.index()).is_some_and(|l| plain_type(p, &l.ty));
    [head, body].into_iter().all(|block| {
        walk::walk(block, &mut |stmt, _| {
            let mut known = match &stmt.kind {
                StmtKind::Let { dst, .. }
                | StmtKind::BoundsCheck { dst, .. }
                | StmtKind::Call { dst: Some(dst), .. } => plain(*dst),
                StmtKind::Switch { arms, .. } => arms.iter().all(|arm| match arm.pattern {
                    Pattern::Some(Some(id)) => plain(id),
                    _ => true,
                }),
                _ => true,
            };
            walk::inputs(stmt, |id, _| known &= plain(id));
            known.then_some(())
        })
        .is_some()
    })
}

/// A 0.1 type through its nominal definitions, which a type alone does not show.
fn plain_type(p: &Program, ty: &Ty) -> bool {
    if ty_02(ty) {
        return false;
    }
    match ty {
        Ty::Struct(id) | Ty::Enum(id) | Ty::Refined(id) => match p.types.get(id.index()) {
            Some(def) if !type_02(def) => match def {
                TypeDef::Struct(s) => s.fields.iter().all(|f| plain_type(p, &f.ty)),
                TypeDef::Refine(r) => plain_type(p, &r.base),
                TypeDef::Enum(_) => true,
            },
            _ => false,
        },
        Ty::Array(t, _) | Ty::Slice(t) => t.is_scalar(p) && plain_type(p, t),
        Ty::Option(t) => plain_type(p, t),
        _ => true,
    }
}

fn block_02(block: &[Stmt]) -> bool {
    block.iter().any(|s| stmt_02(&s.kind))
}

fn place_02(p: &Place) -> bool {
    p.proj.iter().any(Proj::is_02)
}

// A narrowing cast, comparison or match may never give its wide input a local.
fn wide_literal(op: &Operand) -> bool {
    matches!(op, Operand::Const(ConstVal::BigInt { .. }))
        || matches!(op, Operand::Const(ConstVal::Int { ty, .. }) if ty.is_wide())
}

fn arg_02(a: &Arg) -> bool {
    match a {
        Arg::Const(_) => true,
        Arg::Shared(p) | Arg::Mut(p) => place_02(p),
        Arg::Value(_) | Arg::Scratch(_) => false,
    }
}

fn stmt_02(kind: &StmtKind) -> bool {
    if kind.is_02() {
        return true;
    }
    match kind {
        StmtKind::Let { rv, .. } => {
            rv.is_02()
                || match rv {
                    Rvalue::Load(p) | Rvalue::Len(p) | Rvalue::Tag(p) => place_02(p),
                    Rvalue::Cast { arg, .. } => wide_literal(arg),
                    Rvalue::Binary { lhs, rhs, .. } => wide_literal(lhs) || wide_literal(rhs),
                    _ => false,
                }
        }
        StmtKind::BoundsCheck { place, .. } | StmtKind::Assign { place, .. } => place_02(place),
        StmtKind::Call { args, .. } => args.iter().any(arg_02),
        StmtKind::If { then_block, else_block, .. } => block_02(then_block) || block_02(else_block),
        StmtKind::Switch { scrutinee, arms } => {
            wide_literal(scrutinee) || arms.iter().any(|arm| {
                matches!(arm.pattern, Pattern::Bind { .. }) || block_02(&arm.body)
            })
        }
        StmtKind::While { head, body, .. } => block_02(head) || block_02(body),
        StmtKind::Return { .. } | StmtKind::Unreachable | StmtKind::Ghost(_) => false,
        StmtKind::Break { .. }
        | StmtKind::Continue { .. }
        | StmtKind::VariantCheck { .. }
        | StmtKind::RangeCheck { .. }
        | StmtKind::Drop { .. }
        | StmtKind::Spawn { .. }
        | StmtKind::WithLock { .. } => true,
    }
}
