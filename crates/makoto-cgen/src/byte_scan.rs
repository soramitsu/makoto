//! Skip groups of bytes when the only effect of each iteration is advancing the cursor.
use makoto_core::*;

pub(crate) struct Scan {
    pub data: LocalId,
    pub index: LocalId,
    pub end: String,
    pub predicate: Predicate,
}

#[derive(Clone, Copy)]
pub(crate) enum Predicate {
    HighBitSet,
    HighBitClear,
    NotEqual(u8),
}

impl Predicate {
    /// Nonzero if any byte in these words takes the branch, on either byte order.
    pub fn affected(self, words: usize) -> String {
        const HIGH: &str = "UINT64_C(0x8080808080808080)";
        let terms = (0..words).map(|i| format!("words[{i}]"));
        match self {
            Self::HighBitSet => format!("({}) & {HIGH}", terms.collect::<Vec<_>>().join(" | ")),
            Self::HighBitClear => format!("~({}) & {HIGH}", terms.collect::<Vec<_>>().join(" & ")),
            Self::NotEqual(byte) => {
                let repeat = u64::from_le_bytes([byte; 8]);
                terms
                    .map(|w| format!("({w} ^ UINT64_C({repeat}))"))
                    .collect::<Vec<_>>()
                    .join(" | ")
            }
        }
    }
}

pub(crate) fn recognize(f: &Func, head: &[Stmt], cond: &Operand, body: &[Stmt]) -> Option<Scan> {
    use Operand::Copy;
    use StmtKind::{Assign, BoundsCheck, If, Let};
    let [test] = head else { return None };
    let Let {
        dst: active,
        rv:
            Rvalue::Binary {
                op: BinOp::Lt,
                lhs: Copy(index),
                rhs: end,
            },
    } = &test.kind
    else {
        return None;
    };
    if *cond != Copy(*active)
        || f.locals[index.index()].ty != Ty::Int(IntTy::Usize)
        || f.params.iter().any(|p| p.local == *index)
    {
        return None;
    }
    let end = crate::range_checks::immutable_usize(f, end)?;
    let [bound, load, cursor, increment, store, predicate, branch] = body else {
        return None;
    };
    let BoundsCheck {
        dst: checked,
        place: data,
        index: Copy(at),
    } = &bound.kind
    else {
        return None;
    };
    let Let {
        dst: byte,
        rv: Rvalue::Load(element),
    } = &load.kind
    else {
        return None;
    };
    let Let {
        dst: old,
        rv: Rvalue::Load(before),
    } = &cursor.kind
    else {
        return None;
    };
    let Let {
        dst: next,
        rv:
            Rvalue::Binary {
                op: BinOp::Add | BinOp::AddWrap,
                lhs: Copy(i),
                rhs: Operand::Const(one),
            },
    } = &increment.kind
    else {
        return None;
    };
    let Assign {
        place: into,
        src: Copy(new),
    } = &store.kind
    else {
        return None;
    };
    let Let {
        dst: decision,
        rv:
            Rvalue::Binary {
                op,
                lhs: Copy(tested),
                rhs: Operand::Const(limit),
            },
    } = &predicate.kind
    else {
        return None;
    };
    let If {
        cond: Copy(take),
        else_block,
        ..
    } = &branch.kind
    else {
        return None;
    };
    if at != index
        || !data.proj.is_empty()
        || element.local != data.local
        || element.proj != [Proj::Index(*checked)]
        || !matches!(&f.locals[data.local.index()].ty,
            Ty::Slice(t) if **t == Ty::Int(IntTy::U8))
        || !f
            .params
            .iter()
            .any(|p| p.local == data.local && p.mode == ParamMode::Ref)
        || before.local != *index
        || !before.proj.is_empty()
        || into != before
        || i != old
        || new != next
        || one.as_int() != Some((1, IntTy::Usize))
        || tested != byte
        || take != decision
        || !else_block.is_empty()
    {
        return None;
    }
    let (value, IntTy::U8) = limit.as_int()? else {
        return None;
    };
    Some(Scan {
        index: *index,
        data: data.local,
        end,
        predicate: match (*op, u8::try_from(value).ok()?) {
            (BinOp::Ge, 128) | (BinOp::Gt, 127) => Predicate::HighBitSet,
            (BinOp::Lt, 128) | (BinOp::Le, 127) => Predicate::HighBitClear,
            (BinOp::Ne, byte) => Predicate::NotEqual(byte),
            _ => return None,
        },
    })
}
