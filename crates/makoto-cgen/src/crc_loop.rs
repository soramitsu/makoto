//! Recognition of a reflected nibble-table CRC64/XZ reduction in validated Core.
//! Each iteration is checked as a symbolic transfer from an arbitrary CRC and index.
//! Compiler temporaries, source names, spans and source contracts do not identify the loop.

use makoto_core::{
    BinOp, Func, IntTy, LocalId, Operand, ParamMode, Place, Proj, Rvalue, Stmt, StmtKind, Ty, UnOp,
};

pub(crate) struct CrcRange {
    pub data: LocalId,
    pub start: LocalId,
    pub end: LocalId,
}

/// Require the actual sixteen XZ table entries. A different polynomial, reflection
/// convention or even one altered bit must stay on the original execution path.
fn xz_table(words: &[Operand]) -> bool {
    words.len() == 16
        && words.iter().enumerate().all(|(i, word)| {
            let mut v = i as u64;
            for _ in 0..4 {
                v = (v >> 1) ^ (0xc96c_5795_d787_0f42 & 0u64.wrapping_sub(v & 1));
            }
            matches!(word, Operand::Const(c) if c.as_int() == Some((i128::from(v), IntTy::U64)))
        })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Term {
    Crc,
    Position,
    ByteIndex,
    Byte,
    /// State after the byte XOR and then zero, one or two nibble steps.
    Fold(u8),
    Shifted(u8),
    LowNibble(u8),
    TableIndex(u8),
    PolynomialRemainder(u8),
    NextPosition,
    Literal(i128, IntTy),
}

struct Iteration {
    locals: Vec<Option<Term>>,
    table: LocalId,
    crc: LocalId,
    index: LocalId,
    data: LocalId,
    end: LocalId,
}

impl Iteration {
    fn operand(&self, o: &Operand) -> Option<Term> {
        match o {
            Operand::Copy(id) => self.locals[id.index()],
            Operand::Const(c) => c.as_int().map(|(v, t)| Term::Literal(v, t)),
            Operand::Move(_) => None,
        }
    }

    fn load(&self, place: &Place) -> Option<Term> {
        match place.proj.as_slice() {
            [] => self.locals[place.local.index()],
            [Proj::Index(id)] => match self.locals[id.index()]? {
                Term::ByteIndex if place.local == self.data => Some(Term::Byte),
                Term::TableIndex(n) if place.local == self.table => {
                    Some(Term::PolynomialRemainder(n))
                }
                _ => None,
            },
            _ => None,
        }
    }

    fn value(&self, rv: &Rvalue) -> Option<Term> {
        use Term::*;
        match rv {
            Rvalue::Use(op) => self.operand(op),
            Rvalue::Load(place) => self.load(place),
            // Both conversions preserve every value in the recognized domain.
            Rvalue::Cast { arg, to, .. } => match (self.operand(arg)?, to) {
                (Byte, IntTy::U64) => Some(Byte),
                (LowNibble(n), IntTy::Usize) => Some(LowNibble(n)),
                _ => None,
            },
            Rvalue::Binary { op, lhs, rhs } => match (op, self.operand(lhs)?, self.operand(rhs)?) {
                (BinOp::BitXor, Crc, Byte) | (BinOp::BitXor, Byte, Crc) => Some(Fold(0)),
                (BinOp::Shr, Fold(n), Literal(4, IntTy::U32)) if n < 2 => Some(Shifted(n)),
                (BinOp::BitAnd, Fold(n), Literal(15, IntTy::U64))
                | (BinOp::BitAnd, Literal(15, IntTy::U64), Fold(n))
                    if n < 2 =>
                {
                    Some(LowNibble(n))
                }
                (BinOp::BitXor, Shifted(a), PolynomialRemainder(b))
                | (BinOp::BitXor, PolynomialRemainder(b), Shifted(a))
                    if a == b =>
                {
                    Some(Fold(a + 1))
                }
                // i < end at the loop head establishes representability of i + 1.
                (BinOp::Add | BinOp::AddWrap, Position, Literal(1, IntTy::Usize)) => {
                    Some(NextPosition)
                }
                _ => None,
            },
            _ => None,
        }
    }

    fn check(&mut self, body: &[Stmt]) -> Option<()> {
        for stmt in body {
            let (local, value) = match &stmt.kind {
                StmtKind::Ghost(_) => continue,
                StmtKind::Let { dst, rv } => (*dst, self.value(rv)?),
                StmtKind::BoundsCheck { dst, index, place } if place.proj.is_empty() => {
                    let term = match self.operand(index)? {
                        Term::Position if place.local == self.data => Term::ByteIndex,
                        Term::LowNibble(n) if place.local == self.table => Term::TableIndex(n),
                        _ => return None,
                    };
                    (*dst, term)
                }
                StmtKind::Assign { place, src }
                    if place.proj.is_empty()
                        && (place.local == self.crc || place.local == self.index) =>
                {
                    (place.local, self.operand(src)?)
                }
                _ => return None,
            };
            if [self.data, self.end, self.table].contains(&local) {
                return None;
            }
            self.locals[local.index()] = Some(value);
        }
        (self.locals[self.crc.index()] == Some(Term::Fold(2))
            && self.locals[self.index.index()] == Some(Term::NextPosition))
        .then_some(())
    }
}

/// On the optimized path the emitter checks the range against the actual slice. Outside
/// the range, the unchanged Core implementation retains its exact checked-fault behavior.
pub(crate) fn recognize(func: &Func) -> Option<CrcRange> {
    if func.params.len() != 3 || func.ret != Ty::Int(IntTy::U64) || !func.effects.is_empty() {
        return None;
    }
    let ty = |id: LocalId| &func.locals[id.index()].ty;
    let data = func
        .params
        .iter()
        .find(|p| {
            p.mode == ParamMode::Ref
                && matches!(ty(p.local), Ty::Slice(t) if **t == Ty::Int(IntTy::U8))
        })?
        .local;
    let runtime = |s: &&Stmt| !matches!(s.kind, StmtKind::Ghost(_));
    let mut stmts = func.body.as_ref()?.iter().filter(runtime);
    let (mut table, mut crc, mut index) = (None, None, None);
    for _ in 0..3 {
        let StmtKind::Let { dst, rv } = &stmts.next()?.kind else {
            return None;
        };
        match rv {
            Rvalue::Array(words) if xz_table(words) => table = Some(*dst),
            Rvalue::Use(Operand::Const(c)) if c.as_int() == Some((u64::MAX.into(), IntTy::U64)) => {
                crc = Some(*dst)
            }
            Rvalue::Use(Operand::Copy(id)) => index = Some((*dst, *id)),
            Rvalue::Load(place) if place.proj.is_empty() => index = Some((*dst, place.local)),
            _ => return None,
        }
    }
    let (table, crc, (index, start)) = (table?, crc?, index?);
    let StmtKind::While {
        head, cond, body, ..
    } = &stmts.next()?.kind
    else {
        return None;
    };
    let mut head = head.iter().filter(runtime);
    let StmtKind::Let {
        dst,
        rv: Rvalue::Binary {
            op: BinOp::Lt,
            lhs,
            rhs,
        },
    } = &head.next()?.kind
    else {
        return None;
    };
    let Operand::Copy(end) = *rhs else {
        return None;
    };
    if start == end
        || [start, end].iter().any(|id| {
            !func.params.iter().any(|p| {
                p.local == *id && p.mode == ParamMode::Value && *ty(*id) == Ty::Int(IntTy::Usize)
            })
        })
    {
        return None;
    }
    if head.next().is_some() || *cond != Operand::Copy(*dst) || *lhs != Operand::Copy(index) {
        return None;
    }
    let mut iteration = Iteration {
        locals: vec![None; func.locals.len()],
        table,
        crc,
        index,
        data,
        end,
    };
    iteration.locals[crc.index()] = Some(Term::Crc);
    iteration.locals[index.index()] = Some(Term::Position);
    iteration.check(body)?;
    let StmtKind::Let {
        dst,
        rv: Rvalue::Unary {
            op: UnOp::BitNot,
            arg,
        },
    } = &stmts.next()?.kind
    else {
        return None;
    };
    if *arg != Operand::Copy(crc) {
        return None;
    }
    let StmtKind::Return {
        value: Some(Operand::Copy(result)),
    } = &stmts.next()?.kind
    else {
        return None;
    };
    (result == dst && stmts.next().is_none()).then_some(CrcRange { data, start, end })
}
