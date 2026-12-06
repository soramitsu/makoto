// The driver inserts the production function inside this module.
use std::collections::HashSet;

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
enum Op {
    Imp,
    Or,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
enum Term {
    Atom(u32),
    Infix(Op, Box<Term>, Box<Term>),
}

struct Hyp {
    term: Term,
    origin: String,
}

struct Goal {
    hyps: Vec<Hyp>,
}

mod probe {
    use super::*;

    /* PRODUCTION FUNCTION */
}

fn arrow(op: Op, p: u32, q: u32) -> Term {
    Term::Infix(op, Box::new(Term::Atom(p)), Box::new(Term::Atom(q)))
}

fn check(terms: Vec<Term>, expected: &[Term]) {
    let original = terms.clone();
    let mut goal = Goal {
        hyps: terms.into_iter().map(|term| Hyp { term, origin: "source".into() }).collect(),
    };
    probe::apply_implications(&mut goal);
    let (before, after) = goal.hyps.split_at(original.len());
    assert!(before.iter().zip(original).all(|(h, t)| h.term == t && h.origin == "source"));
    assert_eq!(after.iter().map(|h| h.term.clone()).collect::<Vec<_>>(), expected);
    assert!(after.iter().all(|h| h.origin == "implication elimination"));
}

fn main() {
    use Term::Atom;
    let first = arrow(Op::Imp, 0, 1);
    let second = arrow(Op::Imp, 1, 2);
    check(vec![Atom(0), first.clone(), second.clone(), first.clone()], &[Atom(1), Atom(2)]);
    check(vec![Atom(0), second.clone(), first.clone()], &[Atom(1)]);
    check(vec![first.clone(), second.clone()], &[]);
    check(vec![Atom(0), Atom(1), first.clone()], &[]);
    check(vec![Atom(0), arrow(Op::Or, 0, 1)], &[]);
    for (count, expected) in [(127, vec![Atom(1)]), (128, vec![])] {
        let mut hyps = vec![Atom(0); count - 2];
        hyps.extend([first.clone(), second.clone()]);
        check(hyps, &expected);
    }
}
