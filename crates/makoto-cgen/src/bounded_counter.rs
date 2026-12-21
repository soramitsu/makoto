//! Hoist the limit check out of a sequence of conditional unit increments.
//! The regular export still accepts arbitrary counts and limits.
use super::bounded_product::{branches, or_test};
use super::saturating::{binary, binding, local, returns};
use super::Code;
use makoto_core::{Operand::*, StmtKind::*, *};

// A total single-argument increment that leaves full counts unchanged.
// A checked index below the literal bound can take the add arm directly.
pub(super) fn slot(f: &Func, body: &[Stmt]) -> Option<(IntTy, i128)> {
    let [test, guard, add, ret] = body else {
        return None;
    };
    let [p] = f.params.as_slice() else {
        return None;
    };
    let Ty::Int(word) = f.ret else { return None };
    if word.signed()
        || word.is_wide()
        || p.mode != ParamMode::Value
        || p.local != LocalId(0)
        || f.locals.len() != 3
        || f.locals[0].ty != f.ret
    {
        return None;
    }
    let Let {
        dst: LocalId(1),
        rv:
            Rvalue::Binary {
                op: BinOp::Ge,
                lhs,
                rhs: Const(limit),
            },
    } = &test.kind
    else {
        return None;
    };
    let (n, ty) = limit.as_int()?;
    let ([keep], []) = branches(guard, 1)? else {
        return None;
    };
    (ty == word
        && n > 0
        && n <= word.max()
        && *lhs == local(0)
        && returns(keep, local(0))
        && binary(add, 2, BinOp::Add, local(0), Const(ConstVal::int(1, word)))
        && returns(ret, local(2)))
    .then_some((word, n))
}

pub(super) fn emit_slot(code: &mut Code, symbol: &str, word: IntTy, limit: i128) {
    let ty = word.name();
    code.line("#[allow(dead_code)]");
    code.begin(&format!("pub mod slot_{symbol}"));
    code.line("#[derive(Clone, Copy)]");
    code.line("#[repr(transparent)]");
    code.line(format!("pub struct Slot({ty});"));
    code.begin("impl Slot");
    code.line("#[inline(always)]");
    code.begin(&format!("pub fn new(index: {ty}) -> Option<Self>"));
    code.line(format!("(index < {limit}{ty}).then_some(Self(index))"));
    code.end();
    code.line("#[inline(always)]");
    code.begin(&format!("pub fn index(self) -> {ty}"));
    code.line("self.0");
    code.end();
    code.line("#[inline(always)]");
    code.begin(&format!("pub fn advance(self) -> {ty}"));
    code.line("self.0 + 1");
    code.end();
    code.end();
    code.end();
}

// Recognize the complete, total test x < end && x + 1 == end. Once
// x is known to have a successor, equality implies the original guard
// for every end, including zero. MAX can never satisfy the guard.
pub(super) fn successor(f: &Func, body: &[Stmt]) -> Option<IntTy> {
    let [test, guard, select, ret] = body else {
        return None;
    };
    let [x, end] = f.params.as_slice() else {
        return None;
    };
    let Ty::Int(word) = f.locals.first()?.ty else {
        return None;
    };
    let ([add, eq, save], [skip]) = branches(guard, 2)? else {
        return None;
    };
    let ty = Ty::Int(word);
    (x.mode == ParamMode::Value
        && x.local == LocalId(0)
        && end.mode == ParamMode::Value
        && end.local == LocalId(1)
        && !word.signed()
        && !word.is_wide()
        && f.ret == Ty::Int(IntTy::U8)
        && f.locals.len() == 7
        && f.locals[1].ty == ty
        && f.locals[2].ty == Ty::Bool
        && f.locals[3].ty == Ty::Bool
        && f.locals[4].ty == ty
        && f.locals[5].ty == Ty::Bool
        && f.locals[6].ty == f.ret
        && binary(test, 2, BinOp::Lt, local(0), local(1))
        && binary(add, 4, BinOp::Add, local(0), Const(ConstVal::int(1, word)))
        && binary(eq, 5, BinOp::Eq, local(4), local(1))
        && binding(save, 3, Rvalue::Use(local(5)))
        && binding(skip, 3, Rvalue::Use(Const(ConstVal::Bool(false))))
        && super::predicate::byte_result(select, ret, 3, 6))
    .then_some(word)
}

// A comparison produces all ones or all zeros in each lane. Gather the
// high bytes before normalizing them. This lets LLVM use a single TBL and
// a byte shift instead of masking each vector and shuffling the low bytes.
const NEON_SUCCESSORS: &str = r#"#[cfg(all(target_arch = "aarch64", target_endian = "little", target_feature = "neon"))]
if N == 2 || N == 4 {
    use ::core::arch::aarch64::*;
    // SAFETY: NEON is enabled for this target. Only register operations
    // are used. The indices below are checked by ordinary Rust indexing.
    unsafe {
        let lanes = |i: usize| {
            let a = vcombine_u64(vcreate_u64(pairs[i].0), vcreate_u64(pairs[i + 1].0));
            let b = vcombine_u64(vcreate_u64(pairs[i].1), vcreate_u64(pairs[i + 1].1));
            let one = vdupq_n_u64(1);
            let hit = vceqq_u64(vqsubq_u64(b, a), one);
            vreinterpretq_u8_u64(hit)
        };
        let low = lanes(0);
        if N == 2 {
            let packed = vshr_n_u8::<7>(vqtbl1_u8(low, vcreate_u8(0x0f07)));
            let bytes = vget_lane_u16::<0>(vreinterpret_u16_u8(packed)).to_le_bytes();
            results[0] = bytes[0] != 0;
            results[1] = bytes[1] != 0;
        } else {
            let both = uint8x16x2_t(low, lanes(2));
            let packed = vshr_n_u8::<7>(vqtbl2_u8(both, vcreate_u8(0x1f17_0f07)));
            let bytes = vget_lane_u32::<0>(vreinterpret_u32_u8(packed)).to_le_bytes();
            results[0] = bytes[0] != 0;
            results[1] = bytes[1] != 0;
            results[2] = bytes[2] != 0;
            results[3] = bytes[3] != 0;
        }
    }
    return results;
}"#;

pub(super) fn emit_successor(code: &mut Code, symbol: &str, word: IntTy) {
    emit_slot(code, symbol, word, word.max());
    code.line("#[allow(dead_code)]");
    code.begin(&format!("impl slot_{symbol}::Slot"));
    code.line("#[inline(always)]");
    code.begin(&format!(
        "pub fn precedes(self, end: {}) -> bool",
        word.name()
    ));
    code.line("self.advance() == end");
    code.end();
    // A positive difference of one implies both the guard and equality
    // without ever forming an overflowing successor. Independent pairs
    // let LLVM use packed saturating subtraction where available.
    let ty = word.name();
    code.line("#[inline(always)]");
    code.begin(&format!(
        "pub fn check<const N: usize>(pairs: [({ty}, {ty}); N]) -> [bool; N]"
    ));
    // Array::map can leave an out-of-line try_map in multi-unit builds.
    // Keep forward runs within each block for packed loads. Starting at
    // the high end keeps independent pairs together in short unrolled
    // loops. Keep a single forward pass on uneven lengths: a short
    // leading block can disrupt vectorization of the remaining pairs.
    code.line("let mut results = [false; N];");
    if word == IntTy::U64 {
        for line in NEON_SUCCESSORS.lines() {
            code.line(line);
        }
    }
    code.line("let width = if N == 4 || N == 8 { N / 2 } else if N > 32 && N.is_multiple_of(16) { 16 } else { N };");
    code.line("let mut stop = N;");
    code.begin("while stop > 0");
    code.line("let start = stop.saturating_sub(width);");
    code.line("let mut i = start;");
    code.begin("while i < stop");
    code.line("let (index, end) = pairs[i];");
    code.begin("if N < 4");
    code.line("results[i] = index < end && index + 1 == end;");
    code.end();
    code.begin("else");
    code.line("results[i] = end.saturating_sub(index) == 1;");
    code.end();
    code.line("i += 1;");
    code.end();
    code.line("stop = start;");
    code.end();
    code.line("results");
    code.end();
    code.end();
}

pub(super) fn recognize(f: &Func, body: &[Stmt]) -> Option<IntTy> {
    let [test, guard, exit, add, write, full, select, ret] = body else {
        return None;
    };
    let Ty::Int(word) = f.locals.first()?.ty else {
        return None;
    };
    if word.signed()
        || word.is_wide()
        || f.params.len() != 5
        || f.locals.len() != 11
        || f.ret != Ty::Int(IntTy::U8)
        || f.params.iter().enumerate().any(|(i, p)| {
            let mode = if i == 4 {
                ParamMode::RefMut
            } else {
                ParamMode::Value
            };
            p.local.index() != i || p.mode != mode || f.locals[i].ty != Ty::Int(word)
        })
    {
        return None;
    }
    let ([keep, idle], []) = branches(exit, 6)? else {
        return None;
    };
    let ([yes], [no]) = branches(select, 9)? else {
        return None;
    };
    let store = |id| Assign {
        place: Place::local(LocalId(4)),
        src: local(id),
    };
    let tag = |n| Const(ConstVal::int(n, IntTy::U8));
    or_test(guard, 5, 6, BinOp::Ge, 0, local(3))?;
    (binary(test, 5, BinOp::Ne, local(1), local(2))
        && keep.kind == store(0)
        && returns(idle, tag(0))
        && binary(add, 8, BinOp::Add, local(0), Const(ConstVal::int(1, word)))
        && write.kind == store(8)
        && binary(full, 9, BinOp::Eq, local(4), local(3))
        && binding(yes, 10, Rvalue::Use(tag(1)))
        && binding(no, 10, Rvalue::Use(tag(0)))
        && returns(ret, local(10)))
    .then_some(word)
}

// Private fields keep count < limit between calls. A miss preserves the
// state. A hit cannot overflow and returns no successor at the limit.
pub(super) fn emit(code: &mut Code, symbol: &str, word: IntTy) {
    let ty = word.name();
    code.line("#[allow(dead_code)]");
    code.begin(&format!("pub mod active_{symbol}"));
    code.line("#[derive(Clone, Copy)]");
    code.line(format!("pub struct Counter {{ count: {ty}, limit: {ty} }}"));
    code.begin("impl Counter");
    code.line("#[inline(always)]");
    code.begin(&format!(
        "pub fn new(count: {ty}, limit: {ty}) -> Option<Self>"
    ));
    code.line("(count < limit).then_some(Self { count, limit })");
    code.end();
    code.line("#[inline(always)]");
    code.begin(&format!("pub fn bounds(self) -> ({ty}, {ty})"));
    code.line("(self.count, self.limit)");
    code.end();
    code.line("#[inline(always)]");
    code.begin(&format!(
        "pub fn step(self, a: {ty}, b: {ty}) -> ({ty}, Option<Self>)"
    ));
    code.line("let mut next = self;");
    code.begin("if a == b");
    code.line("next.count += 1;");
    code.begin("if next.count == next.limit");
    code.line("return (next.count, None);");
    code.end();
    code.end();
    code.line("(next.count, Some(next))");
    code.end();
    code.end();
    code.end();
}
