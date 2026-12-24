//! A3 §5. The complete claim must be a positive length test on a
//! vector window. Prove the original endpoints ordered, nonempty and in
//! bounds. No hypothesis, alias, projection or nested occurrence is rewritten.
use super::{applied, R};
use ukehi::term::{and, int, le, lt, seq_len, Carrier, Op, Term};
use ukehi::Goal;

fn carrier<'a>(goal: &'a Goal, arg: &Term) -> Option<&'a Carrier> {
    let Term::Var(id) = arg else { return None };
    let mut declarations = goal.binders.iter().filter(|b| b.bv.id == *id);
    let first = declarations.next()?;
    declarations.next().is_none().then_some(&first.carrier)
}

fn sufficient(goal: &Goal) -> Option<Term> {
    let Term::Infix(Op::Gt, len, zero) = &goal.claim else {
        return None;
    };
    if zero.as_ref() != &int(0) {
        return None;
    }
    let [window] = applied(len, "Makoto.Seq.len")? else {
        return None;
    };
    let [elems, lo, hi] = applied(window, "Makoto.V2.list_slice")? else {
        return None;
    };
    let Term::Proj(vector, field) = elems else {
        return None;
    };
    if field != "elems"
        || !matches!(carrier(goal, vector)?, Carrier::Vector(t) if **t == Carrier::Int)
        || carrier(goal, lo)? != &Carrier::Int
        || carrier(goal, hi)? != &Carrier::Int
    {
        return None;
    }
    Some(and(
        le(int(0), lo.clone()),
        and(
            lt(lo.clone(), hi.clone()),
            le(hi.clone(), seq_len(elems.clone())),
        ),
    ))
}

pub(super) fn prepare(goal: &Goal) -> R<Goal> {
    let claim = sufficient(goal).ok_or("no direct nonempty vector slice claim")?;
    Ok(Goal {
        claim,
        ..goal.clone()
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use ukehi::term::{app, infix, Bv};

    #[test]
    fn vector_slice_requires_exact_binders_carriers_and_projection() {
        let v = Bv::new("q");
        let lo = Bv::new("lo");
        let hi = Bv::new("hi");
        let target = |vector, field: &str, high, bound| {
            let slice = app(
                Term::Const("Makoto.V2.list_slice"),
                vec![Term::Proj(Box::new(vector), field.into()), lo.var(), high],
            );
            infix(Op::Gt, seq_len(slice), bound)
        };
        let vector = Carrier::Vector(Box::new(Carrier::Int));
        let goal = Goal {
            binders: [(&v, vector), (&lo, Carrier::Int), (&hi, Carrier::Int)]
                .into_iter()
                .map(|(b, c)| ukehi::GoalBinder {
                    bv: b.clone(),
                    carrier: c,
                    source: String::new(),
                })
                .collect(),
            hyps: vec![],
            claim: target(v.var(), "elems", hi.var(), int(0)),
        };
        let projection = Term::Proj(Box::new(v.var()), "elems".into());
        assert_eq!(
            sufficient(&goal),
            Some(and(
                le(int(0), lo.var()),
                and(lt(lo.var(), hi.var()), le(hi.var(), seq_len(projection)))
            ))
        );
        for i in 0..3 {
            let mut duplicate = goal.clone();
            duplicate.binders.push(goal.binders[i].clone());
            assert!(prepare(&duplicate).is_err());
            let mut wrong = goal.clone();
            wrong.binders[i].carrier = Carrier::Bool;
            assert!(prepare(&wrong).is_err());
        }
        for claim in [
            target(Bv::new("q").var(), "elems", hi.var(), int(0)),
            target(v.var(), "elems", Bv::new("hi").var(), int(0)),
            target(v.var(), "cap", hi.var(), int(0)),
            target(v.var(), "elems", hi.var(), int(1)),
            and(goal.claim.clone(), Term::False),
        ] {
            assert!(prepare(&Goal {
                claim,
                ..goal.clone()
            })
            .is_err());
        }
    }
}
