//! Evaluate a checked comparison predicate under one paired return guard.
//! Predicate helpers run on read-only arguments in their own frames. They
//! introduce no fresh symbols and cannot change either compared execution.
use super::{Bit, Checker, Frame, Value, ONE, ZERO};
use crate::{Arg, Callee, FnId, Func, LocalId, ParamMode, Pattern, Program, StmtKind, SwitchArm};

#[derive(Clone)]
struct Path<'a> {
    live: Bit,
    frame: Frame<'a>,
    callers: Vec<(Frame<'a>, Option<LocalId>)>,
}

fn enter<'a>(cx: &mut Checker, f: &'a Func, args: &[Value]) -> Option<Frame<'a>> {
    if f.params.len() != args.len() || f.partial || !f.effects.is_empty() || f.intrinsic.is_some() {
        return None;
    }
    let mut frame = Frame::new(cx, f)?;
    for (param, value) in f.params.iter().zip(args) {
        if !matches!(param.mode, ParamMode::Value | ParamMode::Ref) {
            return None;
        }
        frame.set(param.local, value.clone())?;
    }
    Some(frame)
}

// Constructor tags of returned enums are concrete on each path. Option
// presence can remain symbolic, including when the payload itself is absent.
pub(super) fn matches(cx: &mut Checker, pattern: &Pattern, value: &Value) -> Option<Bit> {
    match (pattern, value) {
        (Pattern::Wildcard, _) => Some(ONE),
        (Pattern::Some(_) | Pattern::Bind { variant: 1, .. }, Value::Maybe(tag, _)) => Some(*tag),
        (Pattern::None | Pattern::Bind { variant: 0, .. }, Value::Maybe(tag, _)) => {
            cx.bdd.not(*tag)
        }
        (Pattern::Variant(i) | Pattern::Bind { variant: i, .. }, Value::Variant(j, _)) => {
            Some(Bit::from(i == j))
        }
        (Pattern::Variant(i) | Pattern::Bind { variant: i, .. }, Value::Choice(xs)) => {
            Some(xs.get(*i as usize)?.0)
        }
        (Pattern::Bool(want), v) => {
            let bit = v.boolean(cx)?;
            if *want {
                Some(bit)
            } else {
                cx.bdd.not(bit)
            }
        }
        (Pattern::Int(text), v) => {
            // Core validation already checks the literal against the
            // scrutinee type. Compare its exact low bits at that width.
            let literal = if text.starts_with('-') {
                text.parse::<i128>().ok()? as u128
            } else {
                text.parse::<u128>().ok()?
            };
            let mut equal = ONE;
            for (i, bit) in v.word(&mut cx.bdd)?.bits.into_iter().enumerate() {
                let same = if (literal >> i) & 1 == 0 {
                    cx.bdd.not(bit)?
                } else {
                    bit
                };
                equal = cx.bdd.and(equal, same)?;
            }
            Some(equal)
        }
        _ => None,
    }
}

// Bind fields only after proving this arm reachable. A None value
// need never supply a placeholder for a rejected Some arm.
pub(super) fn take<'a>(
    frame: &mut Frame<'a>,
    cx: &mut Checker,
    arm: &'a SwitchArm,
    value: &Value,
) -> Option<()> {
    match &arm.pattern {
        Pattern::Some(Some(dst)) => {
            let Value::Maybe(_, Some(payload)) = value else {
                return None;
            };
            frame.set(*dst, payload.as_ref().clone())?;
        }
        Pattern::Bind { variant, binds } => {
            let fields = match value {
                Value::Variant(_, fields) => fields.as_ref(),
                Value::Choice(xs) => xs.get(*variant as usize)?.1.as_ref(),
                Value::Maybe(_, _) if *variant == 0 => &[],
                Value::Maybe(_, Some(v)) => std::slice::from_ref(v.as_ref()),
                _ => return None,
            };
            if fields.len() != binds.len() {
                return None;
            }
            cx.charge(binds.len())?;
            for (dst, field) in binds.iter().zip(fields) {
                if let Some(dst) = dst {
                    frame.set(*dst, field.clone())?;
                }
            }
        }
        _ => (),
    }
    frame.stack.push(&arm.body);
    Some(())
}

impl<'a> Path<'a> {
    fn fork(&self, cx: &mut Checker, live: Bit) -> Option<Self> {
        cx.charge(self.frame.size())?;
        for (caller, _) in &self.callers {
            cx.charge(caller.size())?;
        }
        Some(Self {
            live,
            ..self.clone()
        })
    }

    fn switch(
        &mut self,
        cx: &mut Checker,
        pending: &mut Vec<Self>,
        value: Value,
        arms: &'a [SwitchArm],
    ) -> Option<()> {
        for arm in arms {
            cx.charge(1)?;
            let test = matches(cx, &arm.pattern, &value)?;
            let hit = cx.bdd.and(self.live, test)?;
            if hit == ZERO {
                continue;
            }
            if hit == self.live {
                return take(&mut self.frame, cx, arm, &value);
            }
            let mut branch = self.fork(cx, hit)?;
            take(&mut branch.frame, cx, arm, &value)?;
            pending.push(branch);
            self.live = cx.bdd.xor(self.live, hit)?;
        }
        None // A live valuation missed every arm.
    }

    fn call(
        &mut self,
        cx: &mut Checker,
        f: &'a Func,
        args: &[Arg],
        dst: Option<LocalId>,
    ) -> Option<()> {
        if self.callers.len() >= 32 {
            return None;
        }
        cx.charge(args.len())?;
        let values = args
            .iter()
            .map(|arg| match arg {
                Arg::Value(_) | Arg::Shared(_) => self.frame.argument(arg),
                _ => None,
            })
            .collect::<Option<Vec<_>>>()?;
        let callee = enter(cx, f, &values)?;
        self.callers
            .push((std::mem::replace(&mut self.frame, callee), dst));
        Some(())
    }
}

/// Return exactly the subset of `live` on which the predicate returns true.
/// Any live fault, fallthrough or unsupported operation aborts the whole proof.
pub(super) fn evaluate(
    cx: &mut Checker,
    p: &Program,
    id: FnId,
    live: Bit,
    args: &[Value],
) -> Option<Bit> {
    if live == ZERO {
        return Some(ZERO);
    }
    let mut pending = vec![Path {
        live,
        frame: enter(cx, p.fns.get(id.index())?, args)?,
        callers: vec![],
    }];
    let mut covered = ZERO;
    let mut yes = ZERO;
    while let Some(mut path) = pending.pop() {
        loop {
            cx.charge(1)?;
            let stmt = path.frame.next()?;
            path.frame.consume()?;
            match stmt {
                StmtKind::If {
                    cond,
                    then_block,
                    else_block,
                } => {
                    let test = path.frame.read(cond)?.boolean(cx)?;
                    let take = cx.bdd.and(path.live, test)?;
                    if take == ZERO {
                        path.frame.stack.push(else_block);
                        continue;
                    }
                    if take != path.live {
                        let skip = cx.bdd.xor(path.live, take)?;
                        let mut branch = path.fork(cx, skip)?;
                        branch.frame.stack.push(else_block);
                        pending.push(branch);
                    }
                    path.live = take;
                    path.frame.stack.push(then_block);
                }
                StmtKind::Switch { scrutinee, arms } => {
                    let value = path.frame.read(scrutinee)?;
                    path.switch(cx, &mut pending, value, arms)?;
                }
                StmtKind::Call {
                    callee: Callee::Fn(target),
                    args,
                    dst,
                    ..
                } => {
                    path.call(cx, p.fns.get(target.index())?, args, *dst)?;
                }
                StmtKind::Return { value } => {
                    let Some((mut caller, dst)) = path.callers.pop() else {
                        let answer = path.frame.read(value.as_ref()?)?.boolean(cx)?;
                        let accepted = cx.bdd.and(path.live, answer)?;
                        yes = cx.bdd.or(yes, accepted)?;
                        covered = cx.bdd.or(covered, path.live)?;
                        break;
                    };
                    match (dst, value) {
                        (Some(dst), Some(v)) => caller.set(dst, path.frame.read(v)?)?,
                        (None, None) => (),
                        _ => return None,
                    }
                    path.frame = caller;
                }
                _ => path.frame.step(cx, path.live, stmt)?,
            }
        }
    }
    (covered == live).then_some(yes)
}
