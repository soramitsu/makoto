//! Structural admission of opaque recursive functions using the natural
//! measure (m+1).toNat. Source expressions and the complete, canonically
//! emitted declaration undergo independent scoped walks over their calls.
mod descent;
pub(crate) mod linked;
mod source;
use crate::defs::{definition, termination_components};
use crate::names::shape;
use crate::term::{infix, int, seq_len, Bv, Carrier, Op, Term};
use descent::{Descent, Measure};
use makoto_base::Diagnostic;
use makoto_core::{Program, Spec, SpecBinOp, SpecFn, SpecKind, Ty};
use std::collections::{BTreeMap, BTreeSet};

const LIMIT: &str = "countdown traversal limit";
const MEASURE: &str = "unsupported recursive measure";
const ARG: &str = "recursive integer argument does not strictly decrease";
const GUARD: &str = "recursive call lacks the required lower bound for its measure";
const MAX_DEPTH: usize = 128;
const MAX_NODES: usize = 32_768;
type Check = Result<(), &'static str>;

/// Outcomes of countdown admission for the recursive declarations of one validated program.
#[derive(Default, Clone, Debug)]
pub struct Countdowns {
    modules: BTreeMap<String, BTreeMap<String, Check>>,
}

impl Countdowns {
    pub fn from_program(p: &Program) -> Result<Self, Diagnostic> {
        let mut table = Self::default();
        let mut seen = BTreeSet::new();
        for f in &p.spec_fns {
            if !seen.insert((&f.name.module, &f.name.name)) {
                return Err(shape(f.span, "duplicate specification function name"));
            }
            if f.recursive {
                let result = assess(p, f)?;
                table
                    .modules
                    .entry(f.name.module.clone())
                    .or_default()
                    .insert(f.name.name.clone(), result);
            }
        }
        Ok(table)
    }
    pub fn contains(&self, module: &str, name: &str) -> bool {
        self.modules
            .get(module)
            .and_then(|m| m.get(name))
            .is_some_and(Result::is_ok)
    }
    pub fn blocked_reason(&self, module: &str, name: &str) -> Option<&str> {
        self.modules.get(module)?.get(name)?.as_ref().err().copied()
    }
}

struct Budget {
    left: usize,
}
impl Budget {
    fn visit(&mut self, depth: usize) -> Check {
        if depth > MAX_DEPTH || self.left == 0 {
            return Err(LIMIT);
        }
        self.left -= 1;
        Ok(())
    }
}

fn measure(f: &SpecFn) -> Option<Measure> {
    let [m] = f.decreases.as_slice() else {
        return None;
    };
    let param = |arg: &Spec, list: bool| {
        let SpecKind::Local(id) = arg.kind else {
            return None;
        };
        let ty = &f.locals.get(id.index())?.ty;
        if !((list && matches!(ty, Ty::Seq(_))) || (!list && *ty == Ty::MathInt)) {
            return None;
        }
        f.params.iter().position(|p| *p == id)
    };
    if m.ty != Ty::MathInt {
        return None;
    }
    match &m.kind {
        SpecKind::Local(_) => Some(Measure::Scalar(param(m, false)?)),
        SpecKind::Binary(SpecBinOp::Sub, a, b) => {
            let (high, low) = (param(a, false)?, param(b, false)?);
            (high != low).then_some(Measure::Interval { high, low })
        }
        SpecKind::SeqLen(s) => Some(Measure::Length(param(s, true)?)),
        _ => None,
    }
}

fn assess(p: &Program, f: &SpecFn) -> Result<Check, Diagnostic> {
    let Some(measure) = measure(f) else {
        if matches!(f.decreases.as_slice(), [Spec { kind: SpecKind::Call(..), .. }])
            && linked::recognize(p, f, &definition(p, f)?)?.is_some()
        {
            return Ok(Ok(()));
        }
        return Ok(Err(MEASURE));
    };
    if f.params.len() > 128 {
        return Ok(Err(LIMIT));
    }
    let params: Vec<_> = f.params.iter().map(|_| Bv::new("parameter")).collect();
    let mut src = source::Source {
        program: p,
        params: f
            .params
            .iter()
            .copied()
            .zip(params.iter().cloned())
            .collect(),
        bound: BTreeMap::new(),
        budget: Budget { left: MAX_NODES },
    };
    let mut raw = Descent::new(&f.name, measure, &params);
    let result = (|| {
        let mut guards = vec![];
        for c in &f.requires {
            guards.push(src.term(&c.prop, 0)?);
        }
        raw.check_requires(&guards)?;
        raw.walk(&src.term(&f.body, 0)?, 0)?;
        Ok(())
    })();
    if result.is_err() {
        return Ok(result);
    }
    let def = definition(p, f)?;
    let carriers_match = match measure {
        Measure::Scalar(i) => def.params[i].1 == Carrier::Int,
        Measure::Interval { high, low } => {
            def.params[high].1 == Carrier::Int && def.params[low].1 == Carrier::Int
        }
        Measure::Length(i) => matches!(def.params[i].1, Carrier::List(_)),
    };
    if !carriers_match {
        return Ok(Err(MEASURE));
    }
    let params: Vec<_> = def.params.iter().map(|(b, _, _)| b.clone()).collect();
    let m = match measure {
        Measure::Scalar(i) => params[i].var(),
        Measure::Interval { high, low } => infix(Op::Sub, params[high].var(), params[low].var()),
        Measure::Length(i) => seq_len(params[i].var()),
    };
    let expected = Term::Proj(Box::new(infix(Op::Add, m, int(1))), "toNat".into());
    if termination_components(p, f, &def)? != [expected] {
        return Ok(Err(MEASURE));
    }
    let mut logic = Descent::new(&f.name, measure, &params);
    if let Err(reason) = logic.walk(&def.body, 0) {
        return Ok(Err(reason));
    }
    if raw.calls == 0 || raw.calls != logic.calls {
        return Ok(Err("original and emitted recursive call sites disagree"));
    }
    Ok(Ok(()))
}

#[cfg(test)]
mod collections_tests;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::term::{app, le, Bv};
    use makoto_core::QName;
    use makoto_core::SpecFnId;
    use makoto_validate::build::*;

    fn fixture(make: impl FnOnce(&mut SpecFnBuilder, SpecFnId, Spec, Spec) -> Spec) -> Program {
        let mut p = ProgramBuilder::new("counter");
        let id = p.reserve_spec_fn();
        let mut f = SpecFnBuilder::new("model", "f", Ty::MathInt);
        let unused = f.param("unused", Ty::MathInt);
        let n = f.param("n", Ty::MathInt);
        let (a, m) = (f.var(unused), f.var(n));
        f.decreases(m.clone());
        let body = make(&mut f, id, a, m);
        p.define_spec_fn(id, f.finish(Some(id), body));
        let entry = p.add_fn(FnBuilder::new("main", "main", Ty::Unit).finish(vec![ret_unit()]));
        p.set_entry(entry);
        let program = p.finish();
        makoto_validate::validate(&program).unwrap();
        program
    }

    fn status(p: &Program) -> Check {
        let table = Countdowns::from_program(p).unwrap();
        assert_eq!(
            table.contains("model", "f"),
            table.blocked_reason("model", "f").is_none()
        );
        assess(p, &p.spec_fns[0]).unwrap()
    }
    fn call(own: SpecFnId, a: Spec, n: Spec) -> Spec {
        s_call(own, vec![a, n], Ty::MathInt)
    }

    #[test]
    fn domain_and_conditional_guards_support_strict_nonunit_steps() {
        let good = fixture(|f, id, a, n| {
            f.requires(s_ge(n.clone(), s_int(0)));
            call(id, a, s_sub(n, s_int(7)))
        });
        assert_eq!(status(&good), Ok(()));
        let local = fixture(|_, id, a, n| {
            s_if(
                s_lt(n.clone(), s_int(0)),
                s_int(0),
                call(id, a, s_sub(n, s_int(1))),
            )
        });
        assert_eq!(status(&local), Ok(()));
        let flipped = fixture(|_, id, a, n| {
            s_if(
                s_lt(n.clone(), s_int(0)),
                call(id, a, s_sub(n, s_int(1))),
                s_int(0),
            )
        });
        assert_eq!(status(&flipped), Err(GUARD));
    }

    #[test]
    fn wrong_measure_division_step_and_unguarded_negative_counts_stay_opaque() {
        let mut p = fixture(|f, id, a, n| {
            f.requires(s_ge(n.clone(), s_int(0)));
            call(id, a, s_sub(n, s_int(1)))
        });
        p.spec_fns[0].decreases = vec![s_int(9)];
        makoto_validate::validate(&p).unwrap();
        assert_eq!(status(&p), Err(MEASURE));
        let wrong_parameter = fixture(|f, id, a, n| {
            f.requires(s_ge(a.clone(), s_int(0)));
            call(id, a, s_sub(n, s_int(1)))
        });
        assert_eq!(status(&wrong_parameter), Err(GUARD));
        let unguarded = fixture(|_, id, a, n| {
            s_if(
                s_eq(n.clone(), s_int(0)),
                s_int(0),
                call(id, a, s_sub(n, s_int(1))),
            )
        });
        assert_eq!(status(&unguarded), Err(GUARD));
        for step in [0, -1] {
            let p = fixture(|f, id, a, n| {
                f.requires(s_ge(n.clone(), s_int(0)));
                call(id, a, s_sub(n, s_int(step)))
            });
            assert_eq!(status(&p), Err(ARG));
        }
        let div = fixture(|f, id, a, n| {
            f.requires(s_ge(n.clone(), s_int(0)));
            call(id, a, s_div(n, s_int(128)))
        });
        assert_eq!(status(&div), Err(GUARD));
    }

    #[test]
    fn unused_rhs_and_nested_self_calls_are_checked_individually() {
        let hidden = fixture(|f, id, a, n| {
            f.requires(s_ge(n.clone(), s_int(0)));
            let unused = f.binder("discard", Ty::MathInt);
            s_let(
                unused,
                call(id, a.clone(), n.clone()),
                call(id, a, s_sub(n, s_int(1))),
            )
        });
        assert_eq!(status(&hidden), Err(ARG));
        let nested = fixture(|f, id, a, n| {
            f.requires(s_ge(n.clone(), s_int(0)));
            s_add(
                s_mul(s_int(2), call(id, a.clone(), n.clone())),
                call(id, a, s_sub(n, s_int(1))),
            )
        });
        assert_eq!(status(&nested), Err(ARG));
        let good = fixture(|f, id, a, n| {
            f.requires(s_ge(n.clone(), s_int(0)));
            let unused = f.binder("discard", Ty::MathInt);
            s_let(
                unused,
                call(id, a.clone(), s_sub(n.clone(), s_int(3))),
                call(id, a, s_sub(n, s_int(1))),
            )
        });
        assert_eq!(status(&good), Ok(()));
    }

    #[test]
    fn emitted_measure_requires_its_own_guard_and_every_call_including_guard_evaluation() {
        let n = Bv::new("n");
        let name = QName::new("model", "f");
        let self_name = Term::SpecFn {
            module: name.module.clone(),
            name: name.name.clone(),
        };
        let call = app(self_name.clone(), vec![infix(Op::Sub, n.var(), int(1))]);
        let guard = le(int(0), n.var());
        let check = |term| {
            let mut state = Descent::new(&name, Measure::Scalar(0), std::slice::from_ref(&n));
            state.walk(&term, 0).map(|_| ())
        };
        let choose =
            |test, yes, no| Term::Dite(Bv::witness(), Box::new(test), Box::new(yes), Box::new(no));
        assert_eq!(check(choose(guard.clone(), call.clone(), int(0))), Ok(()));
        assert_eq!(
            check(choose(guard.clone(), int(0), call.clone())),
            Err(GUARD)
        );
        assert_eq!(
            check(choose(le(call.clone(), n.var()), int(0), int(0))),
            Err(GUARD)
        );
        let hidden = Term::Let(
            Bv::new("discard"),
            Carrier::Int,
            Box::new(app(self_name, vec![n.var()])),
            Box::new(call),
        );
        assert_eq!(check(choose(guard, hidden, int(0))), Err(ARG));
    }
}
