//! Optional use of checked helper specifications. The caller has discharged
//! the program's obligations without assumptions and checked purity and
//! termination. Never inspect a helper body here. An incomplete specification
//! leaves the call pending for ordinary opaque synchronization.
use super::{Bit, Checker, Frame, Value, Word, ONE, ZERO};
use crate::{
    Arg, BinOp, Callee, ConstVal, Func, IntTy, MachineOp as M, ParamMode, Program, Spec,
    SpecBinOp as S, SpecKind as K, StmtKind, Ty, UnOp,
};
use makoto_base::{digest, to_canonical, DigestKind};
use std::rc::Rc;

// Commit to the checked interface, including parameter types, without
// committing to private locals or the positions of clauses within a file.
fn contract_digest(f: &Func) -> Option<String> {
    fn erase_spans(x: &mut serde_json::Value) {
        match x {
            serde_json::Value::Object(map) => {
                map.remove("span");
                map.values_mut().for_each(erase_spans);
            }
            serde_json::Value::Array(xs) => xs.iter_mut().for_each(erase_spans),
            _ => {}
        }
    }
    let types = f
        .params
        .iter()
        .map(|p| Some(&f.locals.get(p.local.index())?.ty))
        .collect::<Option<Vec<_>>>()?;
    let mut value = serde_json::to_value((
        "makoto.opaque-helper-contract.v1",
        &f.name,
        &f.params,
        types,
        &f.ret,
        &f.requires,
        &f.ensures,
    ))
    .ok()?;
    erase_spans(&mut value);
    let bytes = to_canonical(&value).ok()?;
    Some(digest(DigestKind::Core, bytes.as_bytes()).to_hex())
}

struct Outputs {
    // Indexed by parameter slot. Only mutable parameters need writeback.
    post: Vec<Option<Value>>,
    result: Option<Value>,
    missing: usize,
}

// An exact contract can refer to old values and to already determined
// outputs. No guesses are made to break cycles or fill in missing equations.
struct Eval<'a> {
    f: &'a Func,
    before: Vec<Value>,
    out: Outputs,
}

impl Eval<'_> {
    fn solve(
        cx: &mut Checker,
        f: &Func,
        frame: &Frame<'_>,
        live: Bit,
        args: &[Arg],
    ) -> Option<Outputs> {
        if f.partial
            || f.intrinsic.is_some()
            || !f.effects.is_empty()
            || f.ensures.is_empty()
            || args.len() != f.params.len()
        {
            return None;
        }
        cx.charge(args.len())?;
        let mut missing = usize::from(f.ret != Ty::Unit);
        let mut before = Vec::with_capacity(args.len());
        for (i, (arg, param)) in args.iter().zip(&f.params).enumerate() {
            if param.local.index() != i {
                return None;
            }
            match (param.mode, arg) {
                (ParamMode::Value, Arg::Value(_)) | (ParamMode::Ref, Arg::Shared(_)) => {}
                (ParamMode::RefMut, Arg::Mut(_)) => missing += 1,
                _ => return None,
            }
            before.push(frame.argument(arg)?);
        }
        let mut eval = Eval {
            f,
            before,
            out: Outputs {
                post: vec![None; args.len()],
                result: (f.ret == Ty::Unit).then_some(Value::Unit),
                missing,
            },
        };
        // Never restrict the current guard to make a precondition true.
        for pre in &f.requires {
            let ok = eval.expr(cx, live, &pre.prop, true, 0)?.boolean(cx)?;
            if cx.bdd.and(live, ok)? != live {
                return None;
            }
        }
        while eval.out.missing > 0 {
            let previous = eval.out.missing;
            for clause in &f.ensures {
                eval.learn(cx, live, &clause.prop, 0)?;
            }
            if eval.out.missing == previous {
                return None;
            }
        }
        Some(eval.out)
    }

    // Only unconditional conjuncts may supply an equation. In particular a
    // conditional guarantee does not justify using its consequent everywhere.
    fn learn(&mut self, cx: &mut Checker, live: Bit, s: &Spec, depth: usize) -> Option<()> {
        cx.charge(1)?;
        if depth > 48 {
            return None;
        }
        match &s.kind {
            K::Binary(S::And, a, b) => {
                self.learn(cx, live, a, depth + 1)?;
                self.learn(cx, live, b, depth + 1)?;
            }
            K::Binary(S::Eq | S::Iff, a, b) => {
                for (lhs, rhs) in [(a, b), (b, a)] {
                    let target = match &lhs.kind {
                        K::Lift(x) => x,
                        _ => lhs,
                    };
                    let slot = match target.kind {
                        K::Result if self.out.result.is_none() => None,
                        K::Local(id)
                            if self.f.params.get(id.index())?.mode == ParamMode::RefMut
                                && self.out.post.get(id.index())?.is_none() =>
                        {
                            Some(id.index())
                        }
                        _ => continue,
                    };
                    let Some(mut value) = self.expr(cx, live, rhs, false, 0) else {
                        continue;
                    };
                    if matches!(lhs.kind, K::Lift(_)) {
                        let word = value.word(&mut cx.bdd)?;
                        let exact = word.cast(&mut cx.bdd, &target.ty, false)?;
                        value = checked(cx, live, exact)?;
                    }
                    match slot {
                        Some(i) => self.out.post[i] = Some(value),
                        None => self.out.result = Some(value),
                    }
                    self.out.missing -= 1;
                }
            }
            _ => {}
        }
        Some(())
    }

    // Use the same word operations as the executor. A mathematical integer
    // is represented by i128 only when each intermediate is provably exact
    // on this guard. No implicit modular reduction is allowed.
    fn expr(
        &self,
        cx: &mut Checker,
        live: Bit,
        s: &Spec,
        old: bool,
        depth: usize,
    ) -> Option<Value> {
        cx.charge(1)?;
        if depth > 48 {
            return None;
        }
        let child = |cx: &mut Checker, x: &Spec| self.expr(cx, live, x, old, depth + 1);
        let fields = |cx: &mut Checker, xs: &[Spec]| {
            cx.charge(xs.len())?;
            xs.iter().map(|x| child(cx, x)).collect::<Option<Rc<[_]>>>()
        };
        let word = |cx: &mut Checker, x: &Spec| child(cx, x)?.word(&mut cx.bdd);
        let int = |ty, value| Some(Value::Bits(Word::constant(&ConstVal::Int { ty, value })?));
        let operation = match &s.kind {
            K::Local(id) => {
                let i = id.index();
                return if old || self.f.params.get(i)?.mode != ParamMode::RefMut {
                    self.before.get(i).cloned()
                } else {
                    self.out.post.get(i)?.clone()
                };
            }
            K::Result if !old => return self.out.result.clone(),
            K::Old(x) => return self.expr(cx, live, x, true, depth + 1),
            K::Unit => return Some(Value::Unit),
            K::Bool(x) => return Some(Value::Bits(Word::constant(&ConstVal::Bool(*x))?)),
            K::Int(text) => {
                return int(
                    match s.ty {
                        Ty::Int(t) => t,
                        Ty::MathInt | Ty::MathNat => IntTy::I128,
                        _ => return None,
                    },
                    text.clone(),
                )
            }
            K::IntMin(t) => return int(*t, t.min_big().to_string()),
            K::IntMax(t) => return int(*t, t.max_big().to_string()),
            K::Lift(x) => word(cx, x)?.cast(&mut cx.bdd, &Ty::Int(IntTy::I128), false)?,
            K::Neg(x) => word(cx, x)?.unary(&mut cx.bdd, UnOp::Neg)?,
            K::Not(x) => word(cx, x)?.unary(&mut cx.bdd, UnOp::Not)?,
            K::Machine(op, t, xs) => {
                let a = word(cx, xs.first()?)?;
                match op {
                    M::Cast | M::CastWrap => {
                        a.cast(&mut cx.bdd, &Ty::Int(*t), *op == M::CastWrap)?
                    }
                    M::BitNot => a.unary(&mut cx.bdd, UnOp::Not)?,
                    _ => {
                        let b = word(cx, xs.get(1)?)?;
                        a.binary(&mut cx.bdd, machine(*op)?, b)?
                    }
                }
            }
            K::Binary(op, x, y) => {
                let mut a = word(cx, x)?;
                let b = word(cx, y)?;
                if *op == S::Implies {
                    a = a.unary(&mut cx.bdd, UnOp::Not)?.0;
                }
                a.binary(&mut cx.bdd, binary(*op)?, b)?
            }
            K::If(test, yes, no) => {
                let test = child(cx, test)?.boolean(cx)?;
                let take = cx.bdd.and(live, test)?;
                if take == ZERO {
                    return child(cx, no);
                }
                if take == live {
                    return child(cx, yes);
                }
                let skip = cx.bdd.xor(live, take)?;
                let mut a = self
                    .expr(cx, take, yes, old, depth + 1)?
                    .word(&mut cx.bdd)?;
                let b = self.expr(cx, skip, no, old, depth + 1)?.word(&mut cx.bdd)?;
                if a.bits.len() != b.bits.len() {
                    return None;
                }
                for (u, v) in a.bits.iter_mut().zip(b.bits) {
                    let yes = cx.bdd.and(take, *u)?;
                    let no = cx.bdd.and(skip, v)?;
                    *u = cx.bdd.or(yes, no)?;
                }
                return Some(Value::Bits(a));
            }
            K::Some(x) => return Some(Value::Maybe(ONE, Some(Rc::new(child(cx, x)?)))),
            K::None => return Some(Value::Maybe(ZERO, None)),
            K::Variant(_, index, xs) => return Some(Value::Variant(*index, fields(cx, xs)?)),
            K::Struct(_, xs) | K::Array(xs) => return Some(Value::Parts(fields(cx, xs)?)),
            K::Field(x, i) => {
                let Value::Parts(xs) = child(cx, x)? else {
                    return None;
                };
                return xs.get(*i as usize).cloned();
            }
            _ => return None,
        };
        checked(cx, live, operation)
    }
}

fn checked(cx: &mut Checker, live: Bit, (result, fault): (Word, Bit)) -> Option<Value> {
    (cx.bdd.and(live, fault)? == ZERO).then_some(Value::Bits(result))
}

fn binary(op: S) -> Option<BinOp> {
    Some(match op {
        S::Add => BinOp::Add,
        S::Sub => BinOp::Sub,
        S::Mul => BinOp::Mul,
        S::Eq | S::Iff => BinOp::Eq,
        S::Ne => BinOp::Ne,
        S::Lt => BinOp::Lt,
        S::Le => BinOp::Le,
        S::Gt => BinOp::Gt,
        S::Ge => BinOp::Ge,
        S::And => BinOp::BitAnd,
        S::Or | S::Implies => BinOp::BitOr,
        S::Div | S::Mod => return None,
    })
}

fn machine(op: M) -> Option<BinOp> {
    Some(match op {
        M::BitAnd => BinOp::BitAnd,
        M::BitOr => BinOp::BitOr,
        M::BitXor => BinOp::BitXor,
        M::Shl => BinOp::Shl,
        M::ShlWrap => BinOp::ShlWrap,
        M::Shr => BinOp::Shr,
        M::AddWrap => BinOp::AddWrap,
        M::SubWrap => BinOp::SubWrap,
        M::MulWrap => BinOp::MulWrap,
        _ => return None,
    })
}

pub(super) fn apply(
    cx: &mut Checker,
    p: &Program,
    frame: &mut Frame<'_>,
    live: Bit,
    stmt: &StmtKind,
) -> Option<bool> {
    let StmtKind::Call {
        callee: Callee::Fn(id),
        dst,
        args,
        ghost_args,
    } = stmt
    else {
        return Some(false);
    };
    let f = p.fns.get(id.index())?;
    if !ghost_args.is_empty() {
        return Some(false);
    }
    let Some(out) = Eval::solve(cx, f, frame, live, args) else {
        return Some(false);
    };
    // Capture every old value before writing any result. As for ordinary
    // synchronized calls, Core validation guarantees disjoint mutable loans.
    for (arg, slot) in args.iter().zip(out.post) {
        if let Arg::Mut(place) = arg {
            frame.store(cx, place, slot?)?;
        }
    }
    if let Some(dst) = dst {
        frame.set(*dst, out.result?)?;
    }
    frame.consume()?;
    let name = f.name.to_string();
    if let std::collections::btree_map::Entry::Vacant(slot) = cx.stats.contracts.entry(name) {
        slot.insert(contract_digest(f)?);
    }
    Some(true)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Clause, ClauseOrigin, LocalDecl, LocalId, LocalOrigin, Param, Place, QName};
    use makoto_base::Span;

    fn byte(kind: K) -> Spec {
        Spec::new(kind, Ty::Int(IntTy::U8), Span::DUMMY)
    }
    fn clause(kind: K) -> Clause {
        Clause {
            prop: Spec::new(kind, Ty::Bool, Span::DUMMY),
            origin: ClauseOrigin::Inline,
            span: Span::DUMMY,
        }
    }
    fn equality(x: Spec, y: Spec) -> Clause {
        clause(K::Binary(S::Eq, Box::new(x), Box::new(y)))
    }

    // Exercise the summary reader independently of the front end. A missing
    // body here makes accidental dependence on the implementation visible.
    fn helper() -> Func {
        let x = byte(K::Local(LocalId(0)));
        let old = byte(K::Old(Box::new(x.clone())));
        let next = byte(K::Machine(
            M::AddWrap,
            IntTy::U8,
            vec![old, byte(K::Int("1".into()))],
        ));
        Func {
            name: QName::new("lib", "increment"),
            public: false,
            test: false,
            inline_always: false,
            clear_registers: false,
            contract_cases: vec![],
            params: vec![Param {
                local: LocalId(0),
                mode: ParamMode::RefMut,
            }],
            ret: Ty::Int(IntTy::U8),
            locals: vec![LocalDecl {
                origin: LocalOrigin::Source {
                    name: "x".into(),
                    shadow: 0,
                },
                ty: Ty::Int(IntTy::U8),
                ghost: false,
                mutable: false,
                span: Span::DUMMY,
            }],
            requires: vec![],
            ensures: vec![equality(byte(K::Result), x.clone()), equality(next, x)],
            trait_contract: None,
            decreases: vec![],
            effects: vec![],
            body: None,
            intrinsic: None,
            partial: false,
            span: Span::DUMMY,
        }
    }

    fn solve(cx: &mut Checker, f: &Func, live: Bit) -> Option<Outputs> {
        let mut caller = f.clone();
        caller.body = Some(vec![]);
        let mut frame = Frame::new(cx, &caller)?;
        frame.set(LocalId(0), Value::Input(LocalId(0), Ty::Int(IntTy::U8)))?;
        Eval::solve(cx, f, &frame, live, &[Arg::Mut(Place::local(LocalId(0)))])
    }

    #[test]
    fn summaries_use_old_state_and_resolve_dependencies_in_either_order() {
        let mut cx = Checker::new();
        let mut f = helper();
        for _ in 0..2 {
            let out = solve(&mut cx, &f, ONE).unwrap();
            for output in [out.result.as_ref().unwrap(), out.post[0].as_ref().unwrap()] {
                let word = output.word(&mut cx.bdd).unwrap();
                for input in 0..=u8::MAX {
                    let actual = word
                        .bits
                        .iter()
                        .rev()
                        .fold(0, |n, &b| 2 * n + cx.bdd.evaluate(b, &[input]));
                    assert_eq!(actual, usize::from(input.wrapping_add(1)));
                }
            }
            f.ensures.reverse();
        }
    }

    #[test]
    fn neither_conditional_nor_circular_equations_complete_a_contract() {
        let mut cx = Checker::new();
        let mut f = helper();
        let write = f.ensures.pop().unwrap();
        assert!(solve(&mut cx, &f, ONE).is_none());
        let guard = equality(byte(K::Local(LocalId(0))), byte(K::Int("0".into())));
        f.ensures.push(clause(K::Binary(
            S::Implies,
            Box::new(guard.prop),
            Box::new(write.prop),
        )));
        assert!(solve(&mut cx, &f, ONE).is_none());
        f.ensures
            .push(equality(byte(K::Local(LocalId(0))), byte(K::Result)));
        assert!(solve(&mut cx, &f, ONE).is_none());
    }

    #[test]
    fn preconditions_must_hold_over_the_whole_guard() {
        let mut cx = Checker::new();
        let mut f = helper();
        let original = contract_digest(&f).unwrap();
        f.body = Some(vec![]);
        assert_eq!(original, contract_digest(&f).unwrap());
        f.requires.push(equality(
            byte(K::Local(LocalId(0))),
            byte(K::Int("0".into())),
        ));
        assert_ne!(original, contract_digest(&f).unwrap());
        assert!(solve(&mut cx, &f, ONE).is_none());
        let mut zero = ONE;
        for i in 0..8 {
            let bit = cx.bdd.variable(LocalId(0), i).unwrap();
            let off = cx.bdd.not(bit).unwrap();
            zero = cx.bdd.and(zero, off).unwrap();
        }
        assert!(solve(&mut cx, &f, zero).is_some());
    }

    #[test]
    fn math_overflow_cannot_become_machine_wrapping() {
        let mut cx = Checker::new();
        let mut f = helper();
        let math = |kind| Spec::new(kind, Ty::MathInt, Span::DUMMY);
        let max = math(K::Int(i128::MAX.to_string()));
        let one = math(K::Int("1".into()));
        let too_big = math(K::Binary(S::Add, Box::new(max), Box::new(one)));
        let rhs = byte(K::Machine(M::CastWrap, IntTy::U8, vec![too_big]));
        f.ensures[1] = equality(byte(K::Local(LocalId(0))), rhs);
        assert!(solve(&mut cx, &f, ONE).is_none());
    }
}
