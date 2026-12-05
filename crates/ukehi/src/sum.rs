//! Structural admission of one recursive definition schema in validated Core.
//!
//! For a list of length n > 0, the pinned subrange operation drops zero
//! elements and takes n−1. Its length is n−1, so the emitted measure
//! (len+1).toNat strictly decreases. Every element of the prefix is in
//! range when the original list satisfies the u64 guard. Induction on n
//! identifies the definition with the integer sum on those lists. All
//! other lists return the domain guard's explicit zero default.
use crate::defs::{definition, termination_components};
use crate::names::{shape, R};
use crate::term::{and, app, eq, imp, infix, int, le, lt, seq_get, seq_len, Carrier, Op, Term};
use makoto_base::Diagnostic;
use makoto_core::{IntTy, LocalId, Program, Spec, SpecBinOp, SpecFn, SpecFnId, SpecKind, Ty};
use std::collections::{BTreeMap, BTreeSet};

/// Qualified names whose regenerated declarations meet the guarded u64-sum schema.
/// Names can only be inserted by inspecting a program.
#[derive(Clone, Debug, Default)]
pub struct GuardedSums {
    modules: BTreeMap<String, BTreeSet<String>>,
}

impl GuardedSums {
    /// Inspect the same validated Core program supplied to Ukehi's emitter.
    pub fn from_program(p: &Program) -> Result<Self, Diagnostic> {
        let mut sums = Self::default();
        let mut seen = BTreeSet::new();
        for (i, f) in p.spec_fns.iter().enumerate() {
            if !seen.insert((&f.name.module, &f.name.name)) {
                return Err(shape(f.span, "duplicate specification function name"));
            }
            if is_sum(p, f, SpecFnId(i as u32))? {
                sums.modules
                    .entry(f.name.module.clone())
                    .or_default()
                    .insert(f.name.name.clone());
            }
        }
        Ok(sums)
    }

    pub fn contains(&self, module: &str, name: &str) -> bool {
        self.modules
            .get(module)
            .is_some_and(|names| names.contains(name))
    }

    pub fn is_empty(&self) -> bool {
        self.modules.is_empty()
    }
}

// The exact Core call shape also excludes hidden calls in erased expressions,
// such as an unused let, and ties the self call to the declaration's table ID.
fn core_body(body: &Spec, sequence: LocalId, own_id: SpecFnId) -> bool {
    use SpecKind::*;
    let parameter = |t: &Spec| matches!(t.kind, Local(id) if id == sequence);
    let length = |t: &Spec| matches!(&t.kind, SeqLen(s) if parameter(s));
    let numeral = |t: &Spec, n: &str| matches!(&t.kind, Int(literal) if literal == n);
    let last = |t: &Spec| matches!(&t.kind, Binary(SpecBinOp::Sub, n, one) if length(n) && numeral(one, "1"));
    let If(condition, empty, more) = &body.kind else {
        return false;
    };
    let Binary(SpecBinOp::Eq, n, zero) = &condition.kind else {
        return false;
    };
    let Binary(SpecBinOp::Add, call, element) = &more.kind else {
        return false;
    };
    let Call(id, args) = &call.kind else {
        return false;
    };
    let [arg] = args.as_slice() else { return false };
    let SeqSubrange(s, start, end) = &arg.kind else {
        return false;
    };
    let Lift(element) = &element.kind else {
        return false;
    };
    let SeqIndex(a, index) = &element.kind else {
        return false;
    };
    length(n)
        && numeral(zero, "0")
        && numeral(empty, "0")
        && *id == own_id
        && parameter(s)
        && numeral(start, "0")
        && last(end)
        && parameter(a)
        && last(index)
}

fn emitted_body(decl: &Term, self_call: Term, s: Term) -> bool {
    let Term::CDite(Carrier::Int, _, guard, body, default) = decl else {
        return false;
    };
    let Term::Forall(i, Carrier::Int, bounded) = guard.as_ref() else {
        return false;
    };
    let len = seq_len(s.clone());
    let read = seq_get(s.clone(), i.var());
    let wf = imp(
        le(int(0), i.var()),
        imp(
            lt(i.var(), len.clone()),
            and(le(int(0), read.clone()), le(read, int(u64::MAX))),
        ),
    );
    let Term::Dite(_, empty_test, empty_value, step) = body.as_ref() else {
        return false;
    };
    let last = infix(Op::Sub, len.clone(), int(1));
    let prefix = app(
        Term::Const("Makoto.Seq.subrange"),
        vec![s.clone(), int(0), last.clone()],
    );
    bounded.as_ref() == &wf
        && default.as_ref() == &int(0)
        && empty_test.as_ref() == &eq(len, int(0))
        && empty_value.as_ref() == &int(0)
        && step.as_ref() == &infix(Op::Add, app(self_call, vec![prefix]), seq_get(s, last))
}

fn is_sum(p: &Program, f: &SpecFn, own_id: SpecFnId) -> R<bool> {
    if !f.recursive || !f.requires.is_empty() || f.ret != Ty::MathInt {
        return Ok(false);
    }
    let ([s], [measure]) = (f.params.as_slice(), f.decreases.as_slice()) else {
        return Ok(false);
    };
    let Some(param) = f.locals.get(s.index()) else {
        return Ok(false);
    };
    if !matches!(&param.ty, Ty::Seq(el) if **el == Ty::Int(IntTy::U64))
        || !matches!(&measure.kind, SpecKind::SeqLen(arg) if matches!(&arg.kind, SpecKind::Local(id) if id == s))
        || !core_body(&f.body, *s, own_id)
    {
        return Ok(false);
    }
    let def = definition(p, f)?;
    let [(parameter, Carrier::List(element), _)] = def.params.as_slice() else {
        return Ok(false);
    };
    if **element != Carrier::Int || def.result != Carrier::Int {
        return Ok(false);
    }
    let expected_measure = Term::Proj(
        Box::new(infix(Op::Add, seq_len(parameter.var()), int(1))),
        "toNat".into(),
    );
    let self_call = Term::SpecFn {
        module: f.name.module.clone(),
        name: f.name.name.clone(),
    };
    Ok(termination_components(p, f, &def)? == [expected_measure]
        && emitted_body(&def.body, self_call, parameter.var()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::term::Bv;

    #[test]
    fn the_typed_declaration_requires_its_entire_domain_and_zero_default() {
        let s = Bv::new("s").var();
        let i = Bv::new("i");
        let read = seq_get(s.clone(), i.var());
        let len = seq_len(s.clone());
        let guard = |hi| {
            Term::Forall(
                i.clone(),
                Carrier::Int,
                Box::new(imp(
                    le(int(0), i.var()),
                    imp(
                        lt(i.var(), len.clone()),
                        and(le(int(0), read.clone()), le(read.clone(), int(hi))),
                    ),
                )),
            )
        };
        let self_call = Term::SpecFn {
            module: "m".into(),
            name: "f".into(),
        };
        let last = infix(Op::Sub, len.clone(), int(1));
        let prefix = app(
            Term::Const("Makoto.Seq.subrange"),
            vec![s.clone(), int(0), last.clone()],
        );
        let step = infix(
            Op::Add,
            app(self_call.clone(), vec![prefix]),
            seq_get(s.clone(), last),
        );
        let sum = Term::Dite(
            Bv::witness(),
            Box::new(eq(len.clone(), int(0))),
            Box::new(int(0)),
            Box::new(step),
        );
        let matches = |domain, default| {
            let declaration = Term::CDite(
                Carrier::Int,
                Bv::witness(),
                Box::new(domain),
                Box::new(sum.clone()),
                Box::new(default),
            );
            emitted_body(&declaration, self_call.clone(), s.clone())
        };
        assert!(matches(guard(u64::MAX), int(0)));
        assert!(!matches(Term::True, int(0)));
        assert!(!matches(guard(u64::MAX - 1), int(0)));
        assert!(!matches(guard(u64::MAX), int(1)));
    }
}
