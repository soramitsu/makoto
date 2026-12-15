//! A bounded normal form for the SHA recognizer's private copy of Core.
//! Only three-input bitwise expressions, local wrapping sums, the rotation
//! helper and XORs of rotations vary. The closed-graph digest still binds every other
//! operation, operand, type and call, including all loads, stores and checks.
use crate::executable_identity::executable_graph;
use crate::walk::{inputs, walk};
use makoto_base::Digest;
use makoto_core::*;
use BinOp::{AddWrap, BitAnd, BitOr, BitXor, ShlWrap, Shr, Sub, SubWrap};
use Operand::Copy;

pub(super) fn identity(program: &Program, entry: FnId) -> Option<(usize, Digest)> {
    let mut graph = executable_graph(program, entry)?;
    let (compression, helper, rotate) = match graph.fns.as_mut_slice() {
        [compression, rotate] => (compression, FnId(1), rotate),
        [_, compression, rotate] => (compression, FnId(2), rotate),
        _ => return None,
    };
    normalize_rotation(rotate)?;
    normalize_compression(compression, helper)?;
    Some((graph.fns.len(), graph.digest().ok()?))
}

fn binary(op: BinOp, a: LocalId, b: LocalId) -> Rvalue {
    Rvalue::Binary { op, lhs: Copy(a), rhs: Copy(b) }
}

// In the two accepted compression graphs the helper is called only with
// literal counts in 1..32. Subtraction cannot underflow, both shifts are
// defined and their outputs have disjoint bits. Check the entire helper,
// including the data dependencies, before canonicalizing its four steps.
fn normalize_rotation(f: &mut Func) -> Option<()> {
    let [a, b, c, join, ret] = f.body.as_deref_mut()? else { return None };
    let [word, count, x, y, z, result] = [0, 1, 2, 3, 4, 5].map(LocalId);
    let step = |dst, rv| StmtKind::Let { dst, rv };
    let complement = |dst, op| {
        step(
            dst,
            Rvalue::Binary {
                op,
                lhs: Operand::Const(ConstVal::int(32, IntTy::U32)),
                rhs: Copy(count),
            },
        )
    };
    let right = |dst| step(dst, binary(Shr, word, count));
    let left = |dst, shift| step(dst, binary(ShlWrap, word, shift));
    let combines = |first, second| {
        [BitOr, BitXor, AddWrap].into_iter().any(|op| {
            join.kind == step(result, binary(op, first, second))
                || join.kind == step(result, binary(op, second, first))
        })
    };
    if ret.kind != (StmtKind::Return { value: Some(Copy(result)) })
        || ![Sub, SubWrap].into_iter().any(|op| {
            (a.kind == right(x)
                && b.kind == complement(y, op)
                && c.kind == left(z, y)
                && combines(x, z))
                || (a.kind == complement(x, op)
                    && b.kind == left(y, x)
                    && c.kind == right(z)
                    && combines(y, z))
        })
    {
        return None;
    }
    a.kind = right(x);
    b.kind = complement(y, Sub);
    c.kind = left(z, y);
    join.kind = step(result, binary(BitOr, x, z));
    Some(())
}

const MAX_OPS: usize = 8;

struct Slots<'a> {
    locals: &'a [LocalDecl],
    params: usize,
    uses: Vec<usize>,
    removed: Vec<bool>,
}

impl Slots<'_> {
    fn word(&self, id: LocalId) -> Option<()> {
        let local = self.locals.get(id.index())?;
        (id.index() >= self.params && !local.ghost && local.ty == Ty::Int(IntTy::U32)).then_some(())
    }

    // Require contiguous, fresh destinations, local reads only and no
    // intermediate escaping to another statement (including loans or stores).
    // A tree may read the same external word any number of times.
    fn tree(&self, stmts: &[Stmt]) -> Option<(Vec<LocalId>, Vec<LocalId>)> {
        let mut dsts = Vec::new();
        let mut leaves = Vec::new();
        let mut consumed = [false; MAX_OPS];
        for stmt in stmts {
            let StmtKind::Let { dst, ref rv } = stmt.kind else { return None };
            self.word(dst)?;
            let first = *dsts.first().unwrap_or(&dst);
            if self.locals[dst.index()].mutable || dst.index() != first.index() + dsts.len() {
                return None;
            }
            let mut read = |id: LocalId| {
                self.word(id)?;
                if id.index() < first.index() {
                    leaves.push(id);
                } else if id.index() < dst.index() && self.uses[id.index()] == 1 {
                    consumed[id.index() - first.index()] = true;
                } else {
                    return None;
                }
                Some(())
            };
            match *rv {
                Rvalue::Unary { op: UnOp::BitNot, arg: Copy(a) } => read(a)?,
                Rvalue::Binary { lhs: Copy(a), rhs: Copy(b), .. } => {
                    read(a)?;
                    read(b)?;
                }
                _ => return None,
            }
            dsts.push(dst);
        }
        if consumed[..dsts.len() - 1].contains(&false) {
            return None;
        }
        leaves.sort_unstable_by_key(|id| id.index());
        Some((dsts, leaves))
    }

    // Bitwise operations act independently at every bit. These three
    // columns enumerate all eight input triples, exactly, for a single bit.
    fn mask(&self, stmts: &[Stmt]) -> Option<Vec<Rvalue>> {
        let (dsts, mut leaves) = self.tree(stmts)?;
        leaves.dedup();
        let &[a, b, c] = leaves.as_slice() else { return None };
        let [x, y, z] = [0xaa_u8, 0xcc, 0xf0];
        let mut bits = [0u8; MAX_OPS];
        for (i, stmt) in stmts.iter().enumerate() {
            let get = |id: LocalId| {
                if id == a {
                    x
                } else if id == b {
                    y
                } else if id == c {
                    z
                } else {
                    bits[id.index() - dsts[0].index()]
                }
            };
            let StmtKind::Let { ref rv, .. } = stmt.kind else { return None };
            bits[i] = match *rv {
                Rvalue::Unary { op: UnOp::BitNot, arg: Copy(p) } => !get(p),
                Rvalue::Binary { op, lhs: Copy(p), rhs: Copy(q) } => match op {
                    BitAnd => get(p) & get(q),
                    BitOr => get(p) | get(q),
                    BitXor => get(p) ^ get(q),
                    _ => return None,
                },
                _ => return None,
            };
        }
        let table = bits[stmts.len() - 1];
        // Retain the last destinations, including the original result slot.
        // The input ordering matters for Ch and is bound by the graph digest.
        match dsts.as_slice() {
            [.., p, q, _] if table == (x & y) ^ (!x & z) => {
                Some(vec![binary(BitXor, b, c), binary(BitAnd, a, *p), binary(BitXor, c, *q)])
            }
            [.., p, q, r, _] if table == (x & y) ^ (x & z) ^ (y & z) => Some(vec![
                binary(BitXor, a, b),
                binary(BitXor, a, c),
                binary(BitAnd, *p, *q),
                binary(BitXor, a, *r),
            ]),
            _ => None,
        }
    }

    // Normalize two or three calls of the same pure rotation on the
    // same word, connected only by XOR. Each of the N - 1 internal slots
    // is used once globally and all N - 1 XOR inputs are internal. This
    // proves the tree is closed. Intermediates cannot escape or be reused.
    fn rotations(&self, stmts: &mut [Stmt]) -> Option<()> {
        let StmtKind::Call { dst: Some(first), ref args, .. } = stmts[0].kind else {
            return None;
        };
        let Arg::Value(Copy(word)) = *args.first()? else { return None };
        self.word(word)?;
        if word.index() >= first.index() {
            return None;
        }

        let mut calls = Vec::new();
        for (i, stmt) in stmts.iter().enumerate() {
            let dst = match stmt.kind {
                StmtKind::Call { dst: Some(dst), ref args, .. } => {
                    let [Arg::Value(Copy(src)), Arg::Value(Operand::Const(count))] =
                        args.as_slice()
                    else {
                        return None;
                    };
                    let (n, _) = count.as_int()?;
                    if *src != word {
                        return None;
                    }
                    calls.push((n, stmt.kind.clone()));
                    dst
                }
                StmtKind::Let {
                    dst,
                    rv: Rvalue::Binary { op: BitXor, lhs: Copy(a), rhs: Copy(b) },
                } if [a, b].iter().all(|id| (first.index()..dst.index()).contains(&id.index())) => {
                    dst
                }
                _ => return None,
            };
            self.word(dst)?;
            if dst.index() != first.index() + i
                || self.locals[dst.index()].mutable
                || (i + 1 < stmts.len() && self.uses[dst.index()] != 1)
            {
                return None;
            }
        }
        if 2 * calls.len() != stmts.len() + 1 {
            return None;
        }
        calls.sort_unstable_by_key(|(n, _)| *n);
        let mut dst = first;
        for (i, (_, mut call)) in calls.into_iter().enumerate() {
            let StmtKind::Call { dst: out, .. } = &mut call else { return None };
            let prev = dst;
            if i != 0 {
                dst.0 += 1;
            }
            *out = Some(dst);
            stmts[dst.index() - first.index()].kind = call;
            if i != 0 {
                let rv = binary(BitXor, prev, dst);
                dst.0 += 1;
                stmts[dst.index() - first.index()].kind = StmtKind::Let { dst, rv };
            }
        }
        Some(())
    }

    fn normalize(&mut self, block: &mut Block) -> Option<()> {
        let mut i = 0;
        while i < block.len() {
            let is_sum = |s: &Stmt| {
                matches!(s.kind, StmtKind::Let { rv: Rvalue::Binary { op: AddWrap, .. }, .. })
            };
            if let StmtKind::While { body, .. } = &mut block[i].kind {
                self.normalize(body)?;
            } else if matches!(block[i].kind, StmtKind::Call { .. }) {
                if let Some(n) = [5, 3].into_iter().find(|&n| {
                    block.get_mut(i..i + n).and_then(|chunk| self.rotations(chunk)).is_some()
                }) {
                    i += n;
                    continue;
                }
            } else if is_sum(&block[i]) {
                // Only contiguous wrapping adds can be reassociated. In
                // particular we never move an addition through a checked load.
                let n = block[i..].iter().take(MAX_OPS).take_while(|s| is_sum(s)).count();
                if let Some((dsts, leaves)) = self.tree(&block[i..i + n]) {
                    let mut lhs = leaves[0];
                    for (j, &dst) in dsts.iter().enumerate() {
                        block[i + j].kind =
                            StmtKind::Let { dst, rv: binary(AddWrap, lhs, leaves[j + 1]) };
                        lhs = dst;
                    }
                    i += n;
                    continue;
                }
            } else if matches!(block[i].kind, StmtKind::Let { .. }) {
                let n = block[i..]
                    .iter()
                    .take(MAX_OPS)
                    .take_while(|s| {
                        matches!(
                            s.kind,
                            StmtKind::Let {
                                rv: Rvalue::Unary { op: UnOp::BitNot, .. }
                                    | Rvalue::Binary { op: BitAnd | BitOr | BitXor, .. },
                                ..
                            }
                        )
                    })
                    .count();
                if n >= 3 {
                    if let Some(mask) = self.mask(&block[i..i + n]) {
                        let drop = n - mask.len();
                        for stmt in block.drain(i..i + drop) {
                            let StmtKind::Let { dst, .. } = stmt.kind else { return None };
                            self.removed[dst.index()] = true;
                        }
                        for new in mask {
                            let StmtKind::Let { rv, .. } = &mut block[i].kind else { return None };
                            *rv = new;
                            i += 1;
                        }
                        continue;
                    }
                }
            }
            i += 1;
        }
        Some(())
    }
}

fn normalize_compression(f: &mut Func, helper: FnId) -> Option<()> {
    let body = f.body.as_mut()?;
    // The reviewed block uses 141 slots. Allow room for alternative
    // expressions while bounding work on unrelated functions.
    if f.locals.len() > 192 {
        return None;
    }
    let mut slots = Slots {
        locals: &f.locals,
        params: f.params.len(),
        uses: vec![0; f.locals.len()],
        removed: vec![false; f.locals.len()],
    };
    let mut statements = 0;
    walk(body, &mut |s, _| {
        statements += 1;
        if statements > 256 {
            return None;
        }
        // The rotation identities above require a nonzero count below
        // the word width. Verify that restriction on every call site.
        if let StmtKind::Call { callee, args, .. } = &s.kind {
            let [Arg::Value(Copy(_)), Arg::Value(Operand::Const(count))] = args.as_slice() else {
                return None;
            };
            if *callee != Callee::Fn(helper)
                || !matches!(count.as_int(), Some((1..=31, IntTy::U32)))
            {
                return None;
            }
        }
        let mut valid = true;
        inputs(s, |id, _| match slots.uses.get_mut(id.index()) {
            Some(count) => *count += 1,
            None => valid = false,
        });
        valid.then_some(())
    })?;
    slots.normalize(body)?;
    let mut map = Vec::new();
    let mut next = 0;
    f.locals.retain(|_| {
        let keep = !slots.removed[map.len()];
        map.push(keep.then_some(LocalId(next)));
        next += u32::from(keep);
        keep
    });
    remap(body, &map)
}

// Compact the discarded intermediate slots only. Any remaining reference
// to a discarded slot, or a construct outside these kernels, fails closed.
fn remap(block: &mut Block, map: &[Option<LocalId>]) -> Option<()> {
    let rename = |id: &mut LocalId| {
        *id = (*map.get(id.index())?)?;
        Some(())
    };
    let operand = |arg: &mut Operand| match arg {
        Copy(id) => rename(id),
        Operand::Const(_) => Some(()),
        Operand::Move(_) => None,
    };
    let place = |p: &mut Place| {
        rename(&mut p.local)?;
        for projection in &mut p.proj {
            let Proj::Index(id) = projection else { return None };
            rename(id)?;
        }
        Some(())
    };
    for s in block {
        match &mut s.kind {
            StmtKind::Let { dst, rv } => {
                rename(dst)?;
                match rv {
                    Rvalue::Use(arg)
                    | Rvalue::Unary { arg, .. }
                    | Rvalue::Cast { arg, .. }
                    | Rvalue::Repeat { elem: arg, .. } => operand(arg)?,
                    Rvalue::Binary { lhs, rhs, .. } => {
                        operand(lhs)?;
                        operand(rhs)?;
                    }
                    Rvalue::Load(p) => place(p)?,
                    Rvalue::Array(args) => {
                        for arg in args {
                            operand(arg)?;
                        }
                    }
                    _ => return None,
                }
            }
            StmtKind::Assign { place: p, src } => {
                place(p)?;
                operand(src)?;
            }
            StmtKind::BoundsCheck { dst, place: p, index } => {
                rename(dst)?;
                place(p)?;
                operand(index)?;
            }
            StmtKind::While { head, cond, body, .. } => {
                remap(head, map)?;
                operand(cond)?;
                remap(body, map)?;
            }
            StmtKind::Call { dst: Some(dst), args, .. } => {
                rename(dst)?;
                for arg in args {
                    let Arg::Value(value) = arg else { return None };
                    operand(value)?;
                }
            }
            StmtKind::Return { value } => {
                if let Some(arg) = value {
                    operand(arg)?;
                }
            }
            _ => return None,
        }
    }
    Some(())
}
