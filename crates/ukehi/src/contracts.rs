//! [0.2, rules version 2] Intrinsic contracts: what replaces the whole-program `U0006`
//! refusal (`kotowari/04-verification.md` §9.12, D-181, D-200).
//!
//! 1. **Contract lookup (`U0007`).** Every `Heap`, `Sync` and `Host` record carries the
//!    clauses of its declaration in `std::intrinsics`, with origin `Intrinsic`. A record
//!    without one is refused, naming the record and its first caller in table order.
//!    Exempt are the console records (`print_*`, `println`, `read_byte`, `print_bytes`,
//!    `eprint_bytes`), whose rule is the 0.1 rule (no contract), and `os_wipe`, whose H6
//!    contract ("the buffer becomes all zeros, the result is zero") is Ukehi's built-in 0.1
//!    rule and stays so (a 0.1 program keeps its goals, D-193). A record that promises
//!    nothing beyond `wf` carries `ensures true` (the `std::intrinsics` convention of lane
//!    L12), so a missing declaration is never mistaken for an empty contract.
//! 2. **Host shapes (`U0008`).** The clauses of a host record must have exactly the shapes
//!    below (H1–H6); anything else is refused. The shapes are the canonical Core of
//!    ch. 03 §6.2, and they are what lane L4 lowers `std::intrinsics` to:
//!
//!    - H1: no `requires`.
//!    - H2: at most one result-range clause `(-4095 <= result && result <= -1) || S`, or
//!      `true` for `os_unix_seconds` and `os_unix_ms` (success range: any `i64`), where
//!      `S` is built from `&&` and `||` of comparisons (`<`, `<=`, `>`, `>=`, `==`) between
//!      linear terms, and every comparison mentions `result`. A linear term is an integer
//!      literal, `result`, an integer parameter, the length of a slice parameter, `+`, `-`,
//!      unary `-`, and `*` with a literal operand, through `Lift`/`Coerce`/`old`.
//!    - H3: for each `&mut [u8]` parameter `out`, exactly one window clause
//!      `if G { A } else { B }` with
//!      `G = 0 <= a && a <= b && b <= old(out)@.len()`,
//!      `A = out@.len() == old(out)@.len() && out@.subrange(0, a) == old(out)@.subrange(0, a)
//!           && out@.subrange(b, out@.len()) == old(out)@.subrange(b, old(out)@.len())`,
//!      `B = out@ == old(out)@ && result < 0`, where `a` and `b` are linear terms over the
//!      parameters (no `result`), identical in `G` and `A`. Conjunctions may associate
//!      either way. It is encoded as the write-back `list_splice(old, a, b, w<s>)` with a
//!      fresh `w<s>` of length `b - a`, `wf` at `Seq<u8>` (§9.12 H3).
//!    - H4: for the eight pure crypto records only (`os_x25519_public`, `os_x25519_shared`,
//!      `os_mlkem768_public`, `os_mlkem768_decap`, `os_chacha_seal`, `os_chacha_open`,
//!      `os_argon2id`, `os_bls_sign`), at most one clause
//!      `result >= 0 ==> out@.subrange(a, b) == f(x1, …, xk)` where `[a, b)` is `out`'s window,
//!      `f` is any spec function and each `xi` is a linear term or a byte-slice parameter
//!      (`q@`, `q@.subrange(lo, hi)` with linear `lo`, `hi`, or `prefix(q@, n)`, the
//!      used prefix of `std::intrinsics`, with linear `n`). Ukehi never uses `f`'s body:
//!      the call is encoded as the uninterpreted function `Makoto.V2.Host.<record>` of the
//!      prelude (the spec has no Core node for an uninterpreted spec function; the body of `f`
//!      would otherwise become an axiom).
//!    - H5: nothing else.
//!    - H6: `os_wipe` carries no clause, or exactly its 0.1 contract `result == 0` and
//!      `forall |k in 0..out.len()| out[k] == 0`, in that order. Either way the built-in
//!      encoding states it once.

use crate::names::{self, R, U_HOST_CONTRACT_SHAPE, U_NO_CONTRACT};
use makoto_base::{Diagnostic, Span};
use makoto_core::*;

/// The host op's uninterpreted crypto function of H4, as a prelude constant.
pub(crate) fn crypto_symbol(op: HostOp) -> Option<&'static str> {
    Some(match op {
        HostOp::X25519Public => "Makoto.V2.Host.os_x25519_public",
        HostOp::X25519Shared => "Makoto.V2.Host.os_x25519_shared",
        HostOp::MlKem768Public => "Makoto.V2.Host.os_mlkem768_public",
        HostOp::MlKem768Decap => "Makoto.V2.Host.os_mlkem768_decap",
        HostOp::ChachaSeal => "Makoto.V2.Host.os_chacha_seal",
        HostOp::ChachaOpen => "Makoto.V2.Host.os_chacha_open",
        HostOp::Argon2id => "Makoto.V2.Host.os_argon2id",
        HostOp::BlsSign => "Makoto.V2.Host.os_bls_sign",
        _ => return None,
    })
}

/// Whether a record needs an `Intrinsic`-origin contract under rules version 2.
fn needs_contract(i: Intrinsic) -> bool {
    match i {
        Intrinsic::Heap(_) | Intrinsic::Sync(_) => true,
        // `os_wipe` is a 0.1 record with a built-in contract (H6), so a 0.1 program keeps its
        // goals under rules version 2 (D-193). Every other host record needs its declaration;
        // one that promises nothing beyond `wf` carries `ensures true`, so that a missing
        // declaration is never mistaken for an empty contract.
        Intrinsic::Host(op) => op != HostOp::Wipe,
        Intrinsic::PrintInt
        | Intrinsic::PrintUint
        | Intrinsic::PrintBigInt
        | Intrinsic::PrintBigUint
        | Intrinsic::PrintBool
        | Intrinsic::PrintStr
        | Intrinsic::Println
        | Intrinsic::ReadByte
        | Intrinsic::PrintBytes
        | Intrinsic::EprintBytes => false,
    }
}

/// The window of one lent buffer: the parameter (local) and the ends `a`, `b`.
#[derive(Clone, Debug)]
pub(crate) struct Window<'p> {
    pub buffer: LocalId,
    pub a: &'p Spec,
    pub b: &'p Spec,
}

/// What one `ensures` clause of a host record is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ClauseKind {
    /// H2, applied as written.
    Range,
    /// H3: the window of `windows[i]`.
    Window(usize),
    /// H4.
    Crypto,
}

/// A host record's clauses, classified (H2–H4).
#[derive(Clone, Debug, Default)]
pub(crate) struct HostContract<'p> {
    /// The kind of each `ensures` clause, in clause order.
    pub kinds: Vec<ClauseKind>,
    /// The H2 clause, rendered as an ordinary `ensures` fact.
    pub range: Option<&'p Spec>,
    pub windows: Vec<Window<'p>>,
    /// The H4 clause: the buffer it names and the arguments of the uninterpreted function.
    pub crypto: Option<(LocalId, &'p [Spec])>,
}

/// Check every intrinsic record of a rules-version-2 program (`U0007`, `U0008`).
pub(crate) fn check(p: &Program) -> Result<(), Vec<Diagnostic>> {
    let mut errs = Vec::new();
    for (i, f) in p.fns.iter().enumerate() {
        let Some(intr) = f.intrinsic else { continue };
        let has = f.requires.iter().chain(&f.ensures).any(|c| c.origin == ClauseOrigin::Intrinsic);
        if needs_contract(intr) && !has {
            let caller = first_caller(p, FnId(i as u32));
            let mut d = Diagnostic::error(
                U_NO_CONTRACT,
                caller.map(|(_, s)| s).unwrap_or(f.span),
                format!("intrinsic record `{}` has no contract from `std::intrinsics`", f.name),
            );
            if let Some((c, _)) = caller {
                d = d.with_note(format!("first called by `{}`", p.fns[c.index()].name));
            }
            errs.push(d.with_note("rules version 2 applies an intrinsic only through its trusted contract (ch. 04 §9.12 rule 1)"));
            continue;
        }
        if let Intrinsic::Host(op) = intr {
            if let Err(d) = host_contract(p, f, op) {
                errs.push(d);
            }
        }
    }
    if errs.is_empty() {
        Ok(())
    } else {
        Err(errs)
    }
}

/// The first function, in table order, whose body calls `callee`, with the call's span.
fn first_caller(p: &Program, callee: FnId) -> Option<(FnId, Span)> {
    fn find(b: &[Stmt], callee: FnId) -> Option<Span> {
        for s in b {
            let hit = match &s.kind {
                StmtKind::Call { callee: Callee::Fn(f), .. } if *f == callee => Some(s.span),
                StmtKind::Spawn { callee: f, .. } | StmtKind::WithLock { callee: f, .. } if *f == callee => Some(s.span),
                StmtKind::If { then_block, else_block, .. } => find(then_block, callee).or_else(|| find(else_block, callee)),
                StmtKind::Switch { arms, .. } => arms.iter().find_map(|a| find(&a.body, callee)),
                StmtKind::While { head, body, .. } => find(head, callee).or_else(|| find(body, callee)),
                _ => None,
            };
            if hit.is_some() {
                return hit;
            }
        }
        None
    }
    p.fns.iter().enumerate().find_map(|(i, f)| f.body.as_deref().and_then(|b| find(b, callee)).map(|s| (FnId(i as u32), s)))
}

fn refuse(f: &Func, span: Span, msg: impl Into<String>) -> Diagnostic {
    Diagnostic::error(U_HOST_CONTRACT_SHAPE, span, format!("host record `{}`: {}", f.name, msg.into()))
        .with_note("host contracts follow H1–H6 of ch. 04 §9.12 exactly; any other clause shape is refused")
}

/// Classify the clauses of a host record, refusing any shape outside H1–H6 (`U0008`).
pub(crate) fn host_contract<'p>(p: &'p Program, f: &'p Func, op: HostOp) -> R<HostContract<'p>> {
    if op == HostOp::Wipe {
        // H6: no clause (a 0.1 record), or exactly the two clauses of its 0.1 contract, which
        // the built-in encoding states (symex.rs, `HostOp::Wipe`).
        if let Some(c) = f.requires.first() {
            return Err(refuse(f, c.span, "a `requires` clause (H1: the runtime validates every argument)"));
        }
        let buf = match f.params.as_slice() {
            [prm] => prm.local,
            _ => return Err(refuse(f, f.span, "`os_wipe` takes one buffer")),
        };
        match f.ensures.as_slice() {
            [] => {}
            [zero, cleared] if wipe_status(&zero.prop) && wipe_cleared(&cleared.prop, buf) && zero.origin == ClauseOrigin::Intrinsic && cleared.origin == ClauseOrigin::Intrinsic => {}
            _ => {
                let span = f.ensures.first().map_or(f.span, |c| c.span);
                return Err(refuse(f, span, "`os_wipe` carries exactly its 0.1 contract: `ensures result == 0` and `ensures forall |k in 0..out.len()| out[k] == 0` (H6)"));
            }
        }
        return Ok(HostContract::default());
    }
    if let Some(c) = f.requires.first() {
        return Err(refuse(f, c.span, "a `requires` clause (H1: the runtime validates every argument)"));
    }
    let params: Vec<(LocalId, ParamMode, &Ty)> = f
        .params
        .iter()
        .map(|prm| (prm.local, prm.mode, &f.locals[prm.local.index()].ty))
        .collect();
    let buffers: Vec<LocalId> = params.iter().filter(|(_, m, _)| *m == ParamMode::RefMut).map(|(l, _, _)| *l).collect();
    let cx = Shape { p, f, params: &params };
    let mut out = HostContract::default();
    for c in &f.ensures {
        if c.origin != ClauseOrigin::Intrinsic {
            return Err(refuse(f, c.span, "a clause that is not of origin `Intrinsic`"));
        }
        if let Some(w) = cx.window(&c.prop) {
            if out.windows.iter().any(|x| x.buffer == w.buffer) {
                return Err(refuse(f, c.span, "a second window clause for one buffer"));
            }
            out.kinds.push(ClauseKind::Window(out.windows.len()));
            out.windows.push(w);
        } else if let Some((buf, args)) = cx.crypto(&c.prop) {
            if crypto_symbol(op).is_none() {
                return Err(refuse(f, c.span, "`written(out)` outside the eight crypto records (H4)"));
            }
            if out.crypto.is_some() {
                return Err(refuse(f, c.span, "a second determinism clause (H4)"));
            }
            out.crypto = Some((buf, args));
            out.kinds.push(ClauseKind::Crypto);
        } else if cx.range(&c.prop) || (matches!(op, HostOp::UnixSeconds | HostOp::UnixMs) && matches!(bare(&c.prop).kind, SpecKind::Bool(true))) {
            // `ensures true` is the H2 clause of the two records whose success range is any
            // `i64` (ch. 04 §9.12 table).
            if out.range.is_some() {
                return Err(refuse(f, c.span, "a second result-range clause (H2)"));
            }
            out.range = Some(&c.prop);
            out.kinds.push(ClauseKind::Range);
        } else {
            return Err(refuse(f, c.span, "a clause outside the shapes H2–H4"));
        }
    }
    for b in &buffers {
        if !out.windows.iter().any(|w| w.buffer == *b) {
            return Err(refuse(f, f.span, format!("buffer `{}` has no window clause (H3)", names::local_source(&f.locals[b.index()].origin))));
        }
    }
    if let Some((buf, _)) = out.crypto {
        let w = out.windows.iter().find(|w| w.buffer == buf).ok_or_else(|| refuse(f, f.span, "the determinism clause names a buffer without a window"))?;
        // The determinism clause must speak about exactly the window.
        let crypto_clause = f.ensures.iter().find(|c| cx.crypto(&c.prop).is_some()).map(|c| &c.prop);
        if let Some(cc) = crypto_clause {
            if let Some((a, b)) = cx.crypto_range(cc) {
                if !same(a, w.a) || !same(b, w.b) {
                    return Err(refuse(f, cc.span, "`written(out)` names a range other than the buffer's window (H4)"));
                }
            }
        }
    }
    Ok(out)
}

/// H6: `result == 0`.
fn wipe_status(e: &Spec) -> bool {
    matches!(&bare(e).kind, SpecKind::Binary(SpecBinOp::Eq, a, b) if matches!(bare(a).kind, SpecKind::Result) && int_lit(b) == Some(0))
}

/// H6: `forall |k in 0..out.len()| out[k] == 0`, over the buffer's final value.
fn wipe_cleared(e: &Spec, buf: LocalId) -> bool {
    let SpecKind::Forall(bs, body) = &bare(e).kind else { return false };
    let [k] = bs.as_slice() else { return false };
    let Some(range) = &k.range else { return false };
    let is_buf = |s: &Spec| matches!(bare(s).kind, SpecKind::Local(l) if l == buf);
    let lo = int_lit(&range.0) == Some(0);
    let hi = matches!(&bare(&range.1).kind, SpecKind::SeqLen(v) if is_buf(v));
    let cleared = match &bare(body).kind {
        SpecKind::Binary(SpecBinOp::Eq, a, z) => {
            int_lit(z) == Some(0) && matches!(&bare(a).kind, SpecKind::SeqIndex(v, i) if is_buf(v) && matches!(bare(i).kind, SpecKind::Bound(id) if id == k.id))
        }
        _ => false,
    };
    lo && hi && cleared
}

/// Structural equality of specification expressions, ignoring spans.
pub(crate) fn same(a: &Spec, b: &Spec) -> bool {
    fn strip(v: &mut serde_json::Value) {
        match v {
            serde_json::Value::Object(m) => {
                m.remove("span");
                m.values_mut().for_each(strip);
            }
            serde_json::Value::Array(xs) => xs.iter_mut().for_each(strip),
            _ => {}
        }
    }
    let mut x = serde_json::to_value(a).unwrap_or(serde_json::Value::Null);
    let mut y = serde_json::to_value(b).unwrap_or(serde_json::Value::Bool(false));
    strip(&mut x);
    strip(&mut y);
    x == y
}

/// Strip the value-preserving wrappers `Lift`, `Coerce` and `View`.
fn bare(e: &Spec) -> &Spec {
    match &e.kind {
        SpecKind::Lift(a) | SpecKind::Coerce(a) | SpecKind::View(a) => bare(a),
        _ => e,
    }
}

/// The conjuncts of a `&&` tree, in order.
fn conjuncts<'a>(e: &'a Spec, out: &mut Vec<&'a Spec>) {
    match &bare(e).kind {
        SpecKind::Binary(SpecBinOp::And, a, b) => {
            conjuncts(a, out);
            conjuncts(b, out);
        }
        _ => out.push(bare(e)),
    }
}

fn int_lit(e: &Spec) -> Option<i128> {
    match &bare(e).kind {
        SpecKind::Int(s) => s.parse().ok(),
        SpecKind::Neg(a) => int_lit(a).map(|v| -v),
        _ => None,
    }
}

struct Shape<'a, 'p> {
    p: &'p Program,
    f: &'p Func,
    params: &'a [(LocalId, ParamMode, &'p Ty)],
}

impl<'a, 'p> Shape<'a, 'p> {
    fn param(&self, l: LocalId) -> Option<(ParamMode, &'p Ty)> {
        self.params.iter().find(|(x, _, _)| *x == l).map(|(_, m, t)| (*m, *t))
    }

    /// `out` or `old(out)` (through wrappers) naming the `&mut [u8]` parameter `buf`.
    fn is_buffer(&self, e: &Spec, buf: LocalId, old: bool) -> bool {
        match &bare(e).kind {
            SpecKind::Old(a) if old => self.is_buffer(a, buf, false),
            SpecKind::Local(l) if !old => *l == buf,
            _ => false,
        }
    }

    /// The buffer parameter named by `out@` (current) when `old` is false, or `old(out)@`.
    fn buffer_of(&self, e: &Spec, old: bool) -> Option<LocalId> {
        match &bare(e).kind {
            SpecKind::Old(a) if old => self.buffer_of(a, false),
            SpecKind::Local(l) if !old => match self.param(*l) {
                Some((ParamMode::RefMut, Ty::Slice(el))) if **el == Ty::Int(IntTy::U8) => Some(*l),
                _ => None,
            },
            _ => None,
        }
    }

    /// A linear term over the parameters; `result` allowed iff `with_result`. Returns
    /// whether `result` occurs.
    fn linear(&self, e: &Spec, with_result: bool) -> Option<bool> {
        match &bare(e).kind {
            SpecKind::Int(_) => Some(false),
            SpecKind::Result => with_result.then_some(true),
            SpecKind::Old(a) => self.linear(a, false).filter(|r| !r),
            SpecKind::Local(l) => match self.param(*l) {
                Some((ParamMode::Value, t)) if matches!(t, Ty::Int(_)) => Some(false),
                _ => None,
            },
            SpecKind::SeqLen(s) => match &bare(s).kind {
                SpecKind::Local(l) => matches!(self.param(*l), Some((_, Ty::Slice(_)))).then_some(false),
                SpecKind::Old(a) => match &bare(a).kind {
                    SpecKind::Local(l) => matches!(self.param(*l), Some((_, Ty::Slice(_)))).then_some(false),
                    _ => None,
                },
                _ => None,
            },
            SpecKind::Neg(a) => self.linear(a, with_result),
            SpecKind::Binary(SpecBinOp::Add | SpecBinOp::Sub, a, b) => {
                Some(self.linear(a, with_result)? | self.linear(b, with_result)?)
            }
            SpecKind::Binary(SpecBinOp::Mul, a, b) => {
                if int_lit(a).is_some() {
                    self.linear(b, with_result)
                } else if int_lit(b).is_some() {
                    self.linear(a, with_result)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    /// An `&&`/`||` formula of comparisons each mentioning `result`.
    fn result_formula(&self, e: &Spec) -> bool {
        match &bare(e).kind {
            SpecKind::Binary(SpecBinOp::And | SpecBinOp::Or, a, b) => self.result_formula(a) && self.result_formula(b),
            SpecKind::Binary(SpecBinOp::Lt | SpecBinOp::Le | SpecBinOp::Gt | SpecBinOp::Ge | SpecBinOp::Eq, a, b) => {
                match (self.linear(a, true), self.linear(b, true)) {
                    (Some(x), Some(y)) => x || y,
                    _ => false,
                }
            }
            _ => false,
        }
    }

    /// `-4095 <= result && result <= -1`.
    fn error_interval(&self, e: &Spec) -> bool {
        let mut cs = Vec::new();
        conjuncts(e, &mut cs);
        let is_result = |s: &Spec| matches!(bare(s).kind, SpecKind::Result);
        match cs.as_slice() {
            [x, y] => {
                let lo = matches!(&x.kind, SpecKind::Binary(SpecBinOp::Le, a, b) if int_lit(a) == Some(-4095) && is_result(b));
                let hi = matches!(&y.kind, SpecKind::Binary(SpecBinOp::Le, a, b) if is_result(a) && int_lit(b) == Some(-1));
                lo && hi
            }
            _ => false,
        }
    }

    /// H2: `(-4095 <= result && result <= -1) || S`.
    fn range(&self, e: &Spec) -> bool {
        match &bare(e).kind {
            SpecKind::Binary(SpecBinOp::Or, a, b) => self.error_interval(a) && self.result_formula(b),
            _ => false,
        }
    }

    /// H3: the window clause.
    fn window(&self, e: &'p Spec) -> Option<Window<'p>> {
        let SpecKind::If(g, a_part, b_part) = &bare(e).kind else { return None };
        let mut gs = Vec::new();
        conjuncts(g, &mut gs);
        let [g0, g1, g2] = gs.as_slice() else { return None };
        // 0 <= a
        let SpecKind::Binary(SpecBinOp::Le, zero, a) = &g0.kind else { return None };
        if int_lit(zero) != Some(0) {
            return None;
        }
        // a <= b
        let SpecKind::Binary(SpecBinOp::Le, a2, b) = &g1.kind else { return None };
        // b <= old(out)@.len()
        let SpecKind::Binary(SpecBinOp::Le, b2, len) = &g2.kind else { return None };
        let SpecKind::SeqLen(old_out) = &bare(len).kind else { return None };
        let buf = self.buffer_of(old_out, true)?;
        if !same(a, a2) || !same(b, b2) {
            return None;
        }
        if self.linear(a, false) != Some(false) || self.linear(b, false) != Some(false) {
            return None;
        }
        // A: lengths, prefix, suffix.
        let mut xs = Vec::new();
        conjuncts(a_part, &mut xs);
        let [x0, x1, x2] = xs.as_slice() else { return None };
        let eq = |s: &'p Spec| match &s.kind {
            SpecKind::Binary(SpecBinOp::Eq, l, r) => Some((&**l, &**r)),
            _ => None,
        };
        let (l, r) = eq(x0)?;
        let len_of = |s: &Spec, old: bool| matches!(&bare(s).kind, SpecKind::SeqLen(v) if self.is_buffer(v, buf, old));
        if !(len_of(l, false) && len_of(r, true)) {
            return None;
        }
        let sub = |s: &'p Spec| match &bare(s).kind {
            SpecKind::SeqSubrange(v, lo, hi) => Some((&**v, &**lo, &**hi)),
            _ => None,
        };
        let (l, r) = eq(x1)?;
        let (lv, llo, lhi) = sub(l)?;
        let (rv, rlo, rhi) = sub(r)?;
        if !(self.is_buffer(lv, buf, false) && self.is_buffer(rv, buf, true)) {
            return None;
        }
        if int_lit(llo) != Some(0) || int_lit(rlo) != Some(0) || !same(lhi, a) || !same(rhi, a) {
            return None;
        }
        let (l, r) = eq(x2)?;
        let (lv, llo, lhi) = sub(l)?;
        let (rv, rlo, rhi) = sub(r)?;
        if !(self.is_buffer(lv, buf, false) && self.is_buffer(rv, buf, true)) {
            return None;
        }
        if !same(llo, b) || !same(rlo, b) || !len_of(lhi, false) || !len_of(rhi, true) {
            return None;
        }
        // B: unchanged and failed.
        let mut ys = Vec::new();
        conjuncts(b_part, &mut ys);
        let [y0, y1] = ys.as_slice() else { return None };
        let (l, r) = eq(y0)?;
        if !(self.is_buffer(l, buf, false) && self.is_buffer(r, buf, true)) {
            return None;
        }
        match &y1.kind {
            SpecKind::Binary(SpecBinOp::Lt, res, zero) if matches!(bare(res).kind, SpecKind::Result) && int_lit(zero) == Some(0) => {}
            _ => return None,
        }
        Some(Window { buffer: buf, a, b })
    }

    /// The range `(a, b)` written in an H4 clause.
    fn crypto_range(&self, e: &'p Spec) -> Option<(&'p Spec, &'p Spec)> {
        let SpecKind::Binary(SpecBinOp::Implies, _, body) = &bare(e).kind else { return None };
        let SpecKind::Binary(SpecBinOp::Eq, l, _) = &bare(body).kind else { return None };
        let SpecKind::SeqSubrange(_, a, b) = &bare(l).kind else { return None };
        Some((a, b))
    }

    /// H4: `result >= 0 ==> out@.subrange(a, b) == f(x…)`.
    fn crypto(&self, e: &'p Spec) -> Option<(LocalId, &'p [Spec])> {
        let SpecKind::Binary(SpecBinOp::Implies, guard, body) = &bare(e).kind else { return None };
        let ok_guard = match &bare(guard).kind {
            SpecKind::Binary(SpecBinOp::Ge, r, z) => matches!(bare(r).kind, SpecKind::Result) && int_lit(z) == Some(0),
            SpecKind::Binary(SpecBinOp::Le, z, r) => matches!(bare(r).kind, SpecKind::Result) && int_lit(z) == Some(0),
            _ => false,
        };
        if !ok_guard {
            return None;
        }
        let SpecKind::Binary(SpecBinOp::Eq, l, r) = &bare(body).kind else { return None };
        let SpecKind::SeqSubrange(v, a, b) = &bare(l).kind else { return None };
        let buf = self.buffer_of(v, false)?;
        if self.linear(a, false) != Some(false) || self.linear(b, false) != Some(false) {
            return None;
        }
        let SpecKind::Call(_, args) = &bare(r).kind else { return None };
        for x in args {
            let ok = self.linear(x, false) == Some(false) || self.input_bytes(x);
            if !ok {
                return None;
            }
        }
        let _ = self.f;
        Some((buf, args.as_slice()))
    }

    /// A shared byte-slice parameter `q@`, `q@.subrange(lo, hi)` with linear ends, or
    /// `prefix(q@, n)` with linear `n`: the used prefix as `std::intrinsics` writes it (a
    /// total spec function, defined, not uninterpreted). Host clauses come only from that
    /// reviewed file, so the name resolves to its `prefix`.
    fn input_bytes(&self, e: &Spec) -> bool {
        let is_input = |s: &Spec| match &bare(s).kind {
            SpecKind::Local(l) => matches!(self.param(*l), Some((ParamMode::Ref, Ty::Slice(el))) if **el == Ty::Int(IntTy::U8)),
            _ => false,
        };
        match &bare(e).kind {
            SpecKind::SeqSubrange(v, lo, hi) => {
                is_input(v) && self.linear(lo, false) == Some(false) && self.linear(hi, false) == Some(false)
            }
            SpecKind::Call(id, xs) => {
                let named = self.p.spec_fns.get(id.index()).is_some_and(|sf| sf.name.name == "prefix");
                matches!(xs.as_slice(), [v, n] if named && is_input(v) && self.linear(n, false) == Some(false))
            }
            _ => is_input(e),
        }
    }
}
