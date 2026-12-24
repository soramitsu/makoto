//! Right introduction for the implication and universal quantifiers in Ukehi
//! conclusions. Ukehi represents a bounded universal as a universal followed
//! by an implication whose antecedent is the range condition.
use std::collections::BTreeSet;
use ukehi::term::{Op, Printer, Term};
use ukehi::{Goal, GoalBinder, Hyp};

const MAX_INTRODUCTIONS: usize = 128;
const MAX_BINDERS: usize = 4096;
const MAX_HYPOTHESES: usize = 128;

/// Ukehi's original binder identity becomes the arbitrary eigenvariable. Check
/// every earlier premise in its original scope before extending that scope.
/// Repeated printable names are immaterial and a loose occurrence in an
/// earlier premise cannot become bound by opening a later universal. A premise
/// can contain a copy of the opened quantifier. That copy gets a new identity,
/// so nothing learned about the eigenvariable applies inside it.
pub(super) fn open(goal: &Goal) -> Result<Goal, String> {
    open_with_limit(goal, MAX_HYPOTHESES)
}

/// Observed frame proofs subsequently discard irrelevant premises before
/// arithmetic lowering. The same scope checks apply to their full contexts.
pub(super) fn open_frames(goal: &Goal) -> Result<Goal, String> {
    open_with_limit(goal, 4096)
}

/// Whether a premise contains a copy of a quantifier that [`open_frames`] opens.
pub(super) fn opens_a_copy(goal: &Goal) -> bool {
    introduce(goal, 4096).is_ok_and(|opened| opened.repeats_identity())
}

fn open_with_limit(goal: &Goal, max_hyps: usize) -> Result<Goal, String> {
    let mut opened = introduce(goal, max_hyps)?;
    if opened.binders.len() > goal.binders.len() {
        opened.separate_identities();
    }
    Ok(opened)
}

fn introduce(goal: &Goal, max_hyps: usize) -> Result<Goal, String> {
    let mut claim = &goal.claim;
    let mut prefix = Vec::new();
    let mut has_universal = false;
    loop {
        let body = match claim {
            Term::Forall(_, _, body) => {
                has_universal = true;
                body
            }
            Term::Infix(Op::Imp, _, body) => body,
            _ => break,
        };
        if prefix.len() >= MAX_INTRODUCTIONS {
            return Err("native proof limit: universal or implication introductions".into());
        }
        prefix.push(claim);
        claim = body;
    }
    if prefix.is_empty() {
        return Ok(goal.clone());
    }

    if goal.binders.len() > MAX_BINDERS || goal.hyps.len() > max_hyps {
        return Err("native proof limit: binder declarations or hypotheses".into());
    }
    // The same scope lookup Ukehi uses when emitting a goal handles all
    // binder forms, including matches, depends-on-if witnesses and lets.
    let mut scope = Printer::new();
    let mut bound = BTreeSet::new();
    if has_universal {
        for binder in &goal.binders {
            if !bound.insert(binder.bv.id) {
                return Err("duplicate native proof binder".into());
            }
            scope.open(&binder.bv);
        }
        for hyp in &goal.hyps {
            scope.term(&hyp.term).map_err(|e| e.0)?;
        }
    }
    let mut binders = goal.binders.clone();
    let mut hyps = goal.hyps.clone();
    for introduction in prefix {
        match introduction {
            Term::Forall(binder, carrier, _) => {
                if binders.len() >= MAX_BINDERS {
                    return Err("native proof limit: binder declarations".into());
                }
                if !bound.insert(binder.id) {
                    return Err(
                        "universal binder collides with an active native proof binder".into(),
                    );
                }
                scope.open(binder);
                binders.push(GoalBinder {
                    bv: binder.clone(),
                    carrier: carrier.clone(),
                    source: binder.spelling().into(),
                });
            }
            Term::Infix(Op::Imp, premise, _) => {
                if hyps.len() >= max_hyps {
                    return Err(
                        "native proof limit: hypotheses after implication introduction".into(),
                    );
                }
                if has_universal {
                    scope.term(premise).map_err(|e| e.0)?;
                }
                hyps.push(Hyp {
                    term: (**premise).clone(),
                    origin: "implication premise".into(),
                });
            }
            _ => unreachable!("only right-introduction nodes enter the prefix"),
        }
    }
    Ok(Goal {
        binders,
        hyps,
        claim: claim.clone(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use ukehi::term::{and, eq, imp, int, le, lt, Bv, Carrier};

    fn goal(claim: Term) -> Goal {
        Goal {
            binders: vec![],
            hyps: vec![],
            claim,
        }
    }
    fn forall(binder: &Bv, body: Term) -> Term {
        Term::Forall(binder.clone(), Carrier::Int, Box::new(body))
    }

    #[test]
    fn a_copy_of_the_opened_quantifier_gets_a_new_identity() {
        let index = Bv::new("i");
        let all = forall(&index, le(index.var(), int(7)));
        let mut source = goal(all.clone());
        source.hyps.push(Hyp { term: imp(all.clone(), Term::False), origin: String::new() });
        let opened = open(&source).unwrap();
        assert_eq!(opened.binders[0].bv.id, index.id);
        let Term::Infix(Op::Imp, copy, _) = &opened.hyps[0].term else { panic!() };
        let Term::Forall(new, _, body) = copy.as_ref() else { panic!() };
        assert_ne!(new.id, index.id);
        assert_eq!(**body, le(new.var(), int(7)));
        assert!(!opened.repeats_identity());
    }

    /// The claim says that every integer is zero. The goal variable with the same
    /// identity is zero, and that must not prove it.
    #[test]
    fn a_goal_that_repeats_an_identity_proves_nothing() {
        use crate::native_proof::{matrices, witness, Translation};
        let x = Bv::new("x");
        let bind = |claim| Goal {
            binders: vec![GoalBinder { bv: x.clone(), carrier: Carrier::Int, source: String::new() }],
            hyps: vec![Hyp { term: eq(x.var(), int(0)), origin: String::new() }],
            claim,
        };
        let defs = ukehi::DefinitionBodies::default();
        for rule in [Translation::PredicateFacts, Translation::Grounded, Translation::Focused, Translation::Contextual] {
            assert!(matrices(rule, &defs, &bind(forall(&x, eq(x.var(), int(0))))).is_err());
        }
        // With an identity of its own the same claim is an ordinary open goal.
        let mut own = bind(forall(&x, eq(x.var(), int(0))));
        own.separate_identities();
        assert!(!own.repeats_identity());
        for rule in [Translation::PredicateFacts, Translation::Grounded, Translation::Focused, Translation::Contextual] {
            assert!(witness(rule, &defs, &own).is_err());
        }
        assert!(witness(Translation::Focused, &defs, &bind(eq(x.var(), int(0)))).is_ok());
    }

    #[test]
    fn bounded_universal_keeps_its_guard_and_an_arbitrary_variable() {
        let index = Bv::new("i");
        let in_range = and(le(int(0), index.var()), lt(index.var(), int(8)));
        let body = le(index.var(), int(7));
        let opened = open(&goal(forall(&index, imp(in_range.clone(), body.clone())))).unwrap();
        assert_eq!(opened.binders.len(), 1);
        assert_eq!(opened.binders[0].bv.id, index.id);
        assert_eq!(opened.hyps.len(), 1);
        assert_eq!(opened.hyps[0].term, in_range);
        assert_eq!(opened.claim, body);
    }

    #[test]
    fn independent_arbitrary_variables_with_the_same_spelling_cannot_be_identified() {
        let first = Bv::new("x");
        let second = Bv::new("x");
        let body = eq(first.var(), second.var());
        let opened = open(&goal(forall(&first, forall(&second, body.clone())))).unwrap();
        assert_ne!(opened.binders[0].bv.id, opened.binders[1].bv.id);
        assert!(opened.hyps.is_empty());
        assert_eq!(opened.claim, body);
        // The assignment x₁=0, x₂=1 falsifies the opened goal. Picking the
        // same concrete witness twice would incorrectly discharge it.
        let branches = super::super::lower::lower(&opened).unwrap();
        assert!(branches
            .iter()
            .any(|rows| rows.iter().all(|r| r[0] + r[2] >= 0)));
    }

    #[test]
    fn implications_keep_their_direction_and_existentials_stay_closed() {
        let x = Bv::new("x");
        let existential = Term::Exists(x.clone(), Carrier::Int, Box::new(eq(x.var(), int(0))));
        let premise = forall(&x, eq(x.var(), int(0)));
        let opened = open(&goal(imp(premise.clone(), existential.clone()))).unwrap();
        assert!(opened.binders.is_empty());
        assert_eq!(opened.hyps[0].term, premise);
        assert_eq!(opened.claim, existential);
        for claim in [existential, Term::Not(Box::new(forall(&x, Term::False)))] {
            let input = goal(claim);
            assert_eq!(open(&input).unwrap(), input);
        }
    }

    #[test]
    fn rejects_capture_in_earlier_assumptions_and_excess_introductions() {
        let x = Bv::new("x");
        let loose = eq(x.var(), int(0));
        let bound = forall(&x, loose.clone());
        assert!(open(&goal(imp(loose, bound.clone()))).is_err());
        assert!(open(&goal(forall(&x, bound))).is_err());
        let chain = (0..=MAX_INTRODUCTIONS).fold(Term::False, |body, _| imp(Term::True, body));
        assert!(open(&goal(chain)).is_err());
    }
}
