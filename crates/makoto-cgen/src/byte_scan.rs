//! Skip groups of integer elements when the only effect of each iteration is advancing the cursor.
use makoto_core::*;

pub(crate) struct Scan {
    pub data: LocalId,
    pub index: LocalId,
    pub end: String,
    pub predicate: Predicate,
    pub element: IntTy,
}

pub(crate) enum Predicate {
    ByteGroup(ByteTest),
    FirstHit { op: BinOp, threshold: String },
}

pub(crate) enum ByteTest {
    HighBitSet,
    HighBitClear,
    NotEqual(u8),
    Equal,
    FirstMismatch,
}

impl ByteTest {
    /// Nonzero if any byte in these words takes the branch, on either byte order.
    pub fn affected(&self, words: usize) -> String {
        const HIGH: &str = "UINT64_C(0x8080808080808080)";
        let terms = (0..words).map(|i| format!("words[{i}]"));
        match self {
            Self::Equal => {
                // The words have been XORed with the repeated delimiter. Subtracting
                // 1 from every byte sets a high bit in a zero byte. A borrow can
                // also flag its neighbor, so only test for existence in the group.
                let any = terms
                    .map(|w| format!("(({w} - UINT64_C(0x0101010101010101)) & ~{w})"))
                    .collect::<Vec<_>>()
                    .join(" | ");
                format!("({any}) & {HIGH}")
            }
            // XOR with the repeated expected byte leaves any differing bit set.
            Self::FirstMismatch => terms.collect::<Vec<_>>().join(" | "),
            Self::HighBitSet => format!("({}) & {HIGH}", terms.collect::<Vec<_>>().join(" | ")),
            Self::HighBitClear => format!("~({}) & {HIGH}", terms.collect::<Vec<_>>().join(" & ")),
            Self::NotEqual(byte) => {
                let repeat = u64::from_le_bytes([*byte; 8]);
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
    let (test, setup) = head.split_last()?;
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
    let [bound, load, tail @ ..] = body else {
        return None;
    };
    let (cursor, increment, store, predicate, branch, branch_first, inverted) = match tail {
        [c, i, s, p, b] if matches!(b.kind, If { .. }) => (c, i, s, p, b, false, false),
        [p, b, c, i, s] => (c, i, s, p, b, true, false),
        [
            p,
            b @ Stmt {
                kind:
                    If {
                        then_block,
                        else_block,
                        ..
                    },
                ..
            },
        ] => match (then_block.as_slice(), else_block.as_slice()) {
            ([c, i, s], [_]) => (c, i, s, p, b, true, true),
            ([_], [c, i, s]) => (c, i, s, p, b, true, false),
            _ => return None,
        },
        _ => return None,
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
        rv: Rvalue::Binary { op, lhs, rhs },
    } = &predicate.kind
    else {
        return None;
    };
    let If {
        cond: Copy(take),
        then_block,
        else_block,
    } = &branch.kind
    else {
        return None;
    };
    let Ty::Slice(item) = &f.locals[data.local.index()].ty else {
        return None;
    };
    let Ty::Int(word) = **item else { return None };
    if at != index
        || !data.proj.is_empty()
        || element.local != data.local
        || element.proj != [Proj::Index(*checked)]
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
        || take != decision
        || (tail.len() != 2 && !else_block.is_empty())
    {
        return None;
    }
    // Normalize to "element OP threshold", with true meaning take the hit arm.
    let (op, limit) = match (lhs, rhs) {
        (Copy(id), limit) if id == byte && op.is_comparison() => (*op, limit),
        (limit, Copy(id)) if id == byte => (
            match op {
                BinOp::Lt => BinOp::Gt,
                BinOp::Le => BinOp::Ge,
                BinOp::Gt => BinOp::Lt,
                BinOp::Ge => BinOp::Le,
                BinOp::Eq | BinOp::Ne => *op,
                _ => return None,
            },
            limit,
        ),
        _ => return None,
    };
    let op = if inverted {
        match op {
            BinOp::Eq => BinOp::Ne,
            BinOp::Ne => BinOp::Eq,
            BinOp::Lt => BinOp::Ge,
            BinOp::Le => BinOp::Gt,
            BinOp::Gt => BinOp::Le,
            BinOp::Ge => BinOp::Lt,
            _ => return None,
        }
    } else {
        op
    };
    let exit = if inverted { else_block } else { then_block };

    // These literal byte predicates can also accelerate a hit arm that
    // continues the loop. They only skip bytes before the next affected one.
    let packed = match limit {
        Operand::Const(c) if word == IntTy::U8 && !branch_first && setup.is_empty() => {
            match (op, c.as_int()?) {
                (BinOp::Ge, (128, _)) | (BinOp::Gt, (127, _)) => Some(ByteTest::HighBitSet),
                (BinOp::Lt, (128, _)) | (BinOp::Le, (127, _)) => Some(ByteTest::HighBitClear),
                (BinOp::Ne, (value, _)) => Some(ByteTest::NotEqual(u8::try_from(value).ok()?)),
                _ => None,
            }
        }
        _ => None,
    };
    let predicate = if let Some(test) = packed {
        Predicate::ByteGroup(test)
    } else {
        if !matches!(
            exit.as_slice(),
            [Stmt {
                kind: StmtKind::Return { .. },
                ..
            }]
        ) {
            return None;
        }
        let threshold = match limit {
            Operand::Const(ConstVal::Int { ty, value }) if *ty == word => {
                crate::integer::literal(word, value)?
            }
            Copy(id)
                if !f.locals[id.index()].mutable
                    && f.locals[id.index()].ty == Ty::Int(word)
                    && f.params
                        .iter()
                        .any(|p| p.local == *id && p.mode == ParamMode::Value) =>
            {
                format!("v{}", id.0)
            }
            _ => return None,
        };
        Predicate::FirstHit { op, threshold }
    };
    // Skipped bindings must not overwrite an incoming delimiter, limit or cursor.
    let scratch = |id: LocalId| {
        id != *index && !f.locals[id.index()].mutable && !f.params.iter().any(|p| p.local == id)
    };
    if ![*active, *checked, *byte, *old, *next, *decision]
        .into_iter()
        .all(scratch)
    {
        return None;
    }
    let end = match setup {
        [] => crate::range_checks::immutable_usize(f, end)?,
        [
            Stmt {
                kind:
                    Let {
                        dst,
                        rv: Rvalue::Len(p),
                    },
                ..
            },
        ] if p == data && end == &Copy(*dst) && scratch(*dst) => format!("v{}->len", data.local.0),
        _ => return None,
    };
    Some(Scan {
        index: *index,
        element: word,
        data: data.local,
        end,
        predicate,
    })
}
