//! Finite function contracts. Validate every declared equation at the
//! function boundary. Propagate caller states using ONLY these equations,
//! without entering a callee frame or inspecting any assertion proposition.
use super::case_values::{decode, encode};
use super::*;
use crate::normalization::LIMITS;

#[derive(Default)]
struct Table(BTreeMap<FnId, BTreeMap<String, Vec<Value>>>);

/// One state per path to an assertion, projected to its requested locals.
pub type CaseStates = BTreeMap<u32, Vec<Vec<(usize, Value)>>>;

/// Checked contract cases are inseparable from their program.
pub struct CheckedCases<'p> {
    p: &'p Program,
    table: Table,
}

fn eligible(p: &Program, id: FnId) -> bool {
    let f = p.func(id);
    !f.test && !f.params.iter().any(|x| x.mode == ParamMode::Ghost) && pure_call_closure(p, id)
}

fn conclusion(p: &Program, id: FnId, inputs: &[Value], budget: &mut u64) -> Option<Vec<Value>> {
    let params = bind_arguments(p, id, inputs, &[]).ok()?;
    let limits = Limits {
        max_steps: LIMITS.max_steps.min(*budget),
        ..LIMITS
    };
    let mut m = Machine::with_options(p, limits, false, None, &RunOptions::default());
    let (result, mut finals) = m.run_main(id, params).ok()?;
    *budget = budget.checked_sub(m.steps)?;
    let f = p.func(id);
    if m.allocations != 0
        || m.sched.spawned != 0
        || !m.rec.conformance.is_empty()
        || m.rec.dropped != 0
        || !fits(p, &result, &f.ret)
    {
        return None;
    }
    let mut outputs = vec![result];
    for (i, param) in f.params.iter().enumerate() {
        if param.mode == ParamMode::RefMut {
            let value = finals.get_mut(i)?.take_value()?;
            if !fits(p, &value, &f.locals[i].ty) {
                return None;
            }
            outputs.push(value);
        }
    }
    Some(outputs)
}

impl<'p> CheckedCases<'p> {
    /// Check all equations, even those no caller uses. No source test is
    /// executed in this phase. A changed body must meet the same equations.
    pub fn check(p: &'p Program) -> Result<Self, (makoto_base::Span, String)> {
        makoto_validate::validate_partial(p)
            .map_err(|_| (makoto_base::Span::DUMMY, "invalid Core".into()))?;
        let mut table = Table::default();
        let mut budget = 500_000_000u64;
        for (k, f) in p
            .fns
            .iter()
            .enumerate()
            .filter(|(_, f)| !f.contract_cases.is_empty())
        {
            let id = FnId(k as u32);
            if !eligible(p, id) {
                return Err((
                    f.span,
                    format!("unsupported function for contract cases: {}", f.name),
                ));
            }
            let cases = table.0.entry(id).or_default();
            for (i, eq) in f.contract_cases.iter().enumerate() {
                let fail = |reason: &str| {
                    (
                        f.span,
                        format!("contract case {} of {} {reason}", i + 1, f.name),
                    )
                };
                let (input, expected) = eq
                    .split_once(" => ")
                    .ok_or_else(|| fail("requires an input tuple, ` => ` and a result tuple"))?;
                let args = decode(p, f, input)
                    .ok_or_else(|| fail("has a malformed or noncanonical input tuple"))?;
                if cases.contains_key(input) {
                    return Err(fail("repeats an input tuple"));
                }
                let outputs = conclusion(p, id, &args, &mut budget).ok_or_else(|| {
                    fail("could not be evaluated within the permitted types and limits")
                })?;
                if encode(&outputs).as_deref() != Some(expected) {
                    return Err(fail(
                        "does not match the computed result and mutable outputs",
                    ));
                }
                cases.insert(input.to_owned(), outputs);
            }
        }
        Ok(Self { p, table })
    }

    pub fn states(&self, caller: FnId, locals: &BTreeMap<u32, Vec<usize>>) -> Option<CaseStates> {
        if self.table.0.is_empty() {
            return None;
        }
        transfer(self.p, caller, locals, &self.table)
    }
}

// Exact singleton transfer for a nullary caller. At every back edge we
// retain all reached projected states. An absent equation means TOP, so
// discard the entire result. Never turn a stuck prefix into unreachability.
fn transfer<'p>(
    p: &'p Program,
    caller: FnId,
    locals: &BTreeMap<u32, Vec<usize>>,
    table: &Table,
) -> Option<CaseStates> {
    let sites = closed_test_assertions(p, caller)?;
    let mut states: CaseStates = sites.into_iter().map(|k| (k, Vec::new())).collect();
    let limits = Limits {
        max_steps: 2_000_000,
        ..LIMITS
    };
    let mut m = Machine::with_options(p, limits, false, None, &RunOptions::default());
    let mut fr = m.enter(caller, vec![], None).ok()?;
    let mut calls = 0;
    let mut room = 2_000_000usize;
    loop {
        let step = match fr.conts.last_mut()? {
            Cont::Loop { .. } => m.loop_step(&mut fr).ok()?,
            Cont::Block { stmts, pc } => {
                let stmts: &'p [Stmt] = stmts;
                if *pc == stmts.len() {
                    fr.conts.pop();
                    continue;
                }
                let s = &stmts[*pc];
                *pc += 1;
                m.tick().ok()?;
                match &s.kind {
                    StmtKind::Ghost(GhostKind::Assert { .. }) => {
                        if let Some(selected) = locals.get(&s.site.0) {
                            let mut row = Vec::new();
                            for &i in selected {
                                let x = fr.slots.get(i)?.value()?;
                                charge(x, &mut room)?;
                                row.push((i, x.clone()));
                            }
                            let rows = states.get_mut(&s.site.0)?;
                            if rows.len() >= 4096 {
                                return None;
                            }
                            rows.push(row);
                        }
                        continue;
                    }
                    StmtKind::Call {
                        dst,
                        callee: Callee::Fn(id),
                        args,
                        ghost_args,
                    } => {
                        if !ghost_args.is_empty() || calls >= 65536 {
                            return None;
                        }
                        let f = p.func(*id);
                        let mut pending = Pending {
                            dst: *dst,
                            writeback: vec![],
                            scratch: 0,
                            lock: None,
                        };
                        let mut params = vec![];
                        m.bind_args(&mut fr, f, 0, args, vec![], &mut params, &mut pending)
                            .ok()?;
                        let inputs = params
                            .iter()
                            .map(|s| s.value().cloned())
                            .collect::<Option<Vec<_>>>()?;
                        let mut values = table.0.get(id)?.get(&encode(&inputs)?)?.iter().cloned();
                        let result = values.next()?;
                        for (k, prm) in f.params.iter().enumerate() {
                            if prm.mode == ParamMode::RefMut {
                                params[k] = Slot::Val(values.next()?);
                            }
                        }
                        if values.next().is_some() {
                            return None;
                        }
                        m.complete_call(&mut fr, pending, result, params).ok()?;
                        calls += 1;
                        continue;
                    }
                    _ => m.stmt(&mut fr, s).ok()?,
                }
            }
        };
        match step {
            Step::Next => {}
            Step::Enter(b) => fr.conts.push(Cont::Block { stmts: b, pc: 0 }),
            Step::Loop(s) => fr.conts.push(Cont::Loop {
                s,
                phase: LoopPhase::Top,
                first: true,
                previous: None,
            }),
            Step::Break(d) => Machine::exit_loops(&mut fr, d, true).ok()?,
            Step::Continue(d) => Machine::exit_loops(&mut fr, d, false).ok()?,
            Step::Return(Value::Unit) if calls > 0 => return Some(states),
            _ => return None,
        }
    }
}

fn charge(x: &Value, room: &mut usize) -> Option<()> {
    *room = room.checked_sub(1)?;
    match x {
        Value::Option(Some(x)) => charge(x, room)?,
        Value::Array(xs) | Value::Struct(_, xs) | Value::Variant(_, _, xs) => {
            for x in xs {
                charge(x, room)?;
            }
        }
        _ => {}
    }
    Some(())
}
