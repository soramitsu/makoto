//! Small counting loops need literal indices before the Metal optimizer
//! decides whether thread arrays can be promoted. A pragma can survive into
//! AIR without expanding any iterations.
use super::Rotation;
use makoto_core::{BinOp, ConstVal, Func, Operand, Rvalue, Stmt, StmtKind, Ty};

const MAX_TRIPS: usize = 8;
const MAX_EXPANDED: usize = 512;

pub(super) fn trips(
    f: &Func,
    prefix: &[Stmt],
    head: &[Stmt],
    cond: &Operand,
    body: &[Stmt],
) -> Option<usize> {
    use StmtKind::*;
    let [test] = head else { return None };
    let Let {
        dst,
        rv:
            Rvalue::Binary {
                op: BinOp::Lt,
                lhs: Operand::Copy(index),
                rhs: Operand::Const(end),
            },
    } = &test.kind
    else {
        return None;
    };
    let Ty::Int(ty) = f.locals[index.index()].ty else {
        return None;
    };
    if ty.signed() || *cond != Operand::Copy(*dst) || dst == index {
        return None;
    }
    let init = prefix.iter().rev().find(|s| !matches!(s.kind, Ghost(_)))?;
    let start = match &init.kind {
        Let {
            dst,
            rv: Rvalue::Use(Operand::Const(x)),
        } if dst == index => x,
        Assign {
            place,
            src: Operand::Const(x),
        } if place.local == *index && place.proj.is_empty() => x,
        _ => return None,
    };
    let count = usize::try_from(end.as_int()?.0.checked_sub(start.as_int()?.0)?).ok()?;
    if !(1..=MAX_TRIPS).contains(&count) || count.checked_mul(body.len())? > MAX_EXPANDED {
        return None;
    }
    let one = Operand::Const(ConstVal::int(1, ty));
    let work = crate::parallel_loops::before_increment(body, *index, &one)?;
    // No jumps, calls, nested loops, or other definitions of the cursor.
    // Avoid duplicating array constructors with potentially large initializers.
    for s in work {
        match &s.kind {
            Let { dst, .. } | BoundsCheck { dst, .. }
                if dst != index && !matches!(f.locals[dst.index()].ty, Ty::Array(..)) => {}
            Assign { place, .. }
                if place.local != *index
                    && (!place.proj.is_empty()
                        || !matches!(f.locals[place.local.index()].ty, Ty::Array(..))) => {}
            Ghost(_) => {}
            _ => return None,
        }
    }
    Some(count)
}

/// Recognize adjacent shifts of the same unchanged unsigned 64-bit value.
/// Only substitute the OR result. Either shift can also have other users.
pub(super) fn rotation(
    f: &Func,
    prefix: &[Stmt],
    rv: &Rvalue,
    policy: Rotation,
    name: impl Fn(makoto_core::LocalId) -> String,
) -> Option<String> {
    if policy == Rotation::Native {
        return None;
    }
    let Rvalue::Binary {
        op: BinOp::BitOr,
        lhs: Operand::Copy(lo),
        rhs: Operand::Copy(hi),
    } = rv
    else {
        return None;
    };
    let [.., a, b] = prefix else { return None };
    let shift = |s: &Stmt| {
        let StmtKind::Let {
            dst,
            rv:
                Rvalue::Binary {
                    op,
                    lhs: Operand::Copy(x),
                    rhs: Operand::Const(n),
                },
        } = &s.kind
        else {
            return None;
        };
        let n = u32::try_from(n.as_int()?.0).ok()?;
        (1..64).contains(&n).then_some((*dst, *op, *x, n))
    };
    let (d1, op1, x, k1) = shift(a)?;
    let (d2, op2, y, k2) = shift(b)?;
    if x != y
        || x == d1
        || x == d2
        || d1 == d2
        || k1 + k2 != 64
        || !((d1 == *lo && d2 == *hi) || (d1 == *hi && d2 == *lo))
        || !matches!(
            f.locals[x.index()].ty,
            Ty::Int(makoto_core::IntTy::U64 | makoto_core::IntTy::Usize)
        )
    {
        return None;
    }
    let right = match (op1, op2) {
        (BinOp::Shr, BinOp::ShlWrap | BinOp::Shl) => k1,
        (BinOp::ShlWrap | BinOp::Shl, BinOp::Shr) => k2,
        _ => return None,
    };
    let policy = policy.for_distance(right);
    // Metal on Apple Silicon is little-endian. For a right turn of 16
    // bits, the second halfword becomes the new least significant one.
    if policy == Rotation::Swizzle && right % 16 == 0 {
        let order = match right {
            16 => "yzwx",
            32 => "zwxy",
            48 => "wxyz",
            _ => return None,
        };
        return Some(format!(
            "as_type<ulong>(as_type<ushort4>({}).{order})",
            name(x)
        ));
    }
    // A half turn just swaps the words. Never shift a 32-bit word by 32.
    let words = format!("as_type<uint2>({})", name(x));
    let r = right % 32;
    if policy == Rotation::Scalar {
        let (lo, hi) = if right >= 32 { ("y", "x") } else { ("x", "y") };
        let lane = |a, b| {
            if r == 0 {
                format!("{words}.{a}")
            } else {
                format!("({words}.{a} >> {r}) | ({words}.{b} << {})", 32 - r)
            }
        };
        return Some(format!(
            "as_type<ulong>(uint2({}, {}))",
            lane(lo, hi),
            lane(hi, lo)
        ));
    }
    let swap = format!("{words}.yx");
    let (low, high) = if right >= 32 {
        (swap, words)
    } else {
        (words, swap)
    };
    Some(if r == 0 {
        format!("as_type<ulong>({low})")
    } else {
        format!("as_type<ulong>(({low} >> {r}) | ({high} << {}))", 32 - r)
    })
}
