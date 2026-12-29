//! Check whether the hypotheses and the negation of the claim can coexist.
//! Equality is a congruence for each nonbinding constructor. Binders are
//! opaque here, so an equality about an outer term cannot capture a local.
pub(super) mod arithmetic;
mod closure;
mod linear_equalities;
mod order;
use std::collections::HashMap;
use ukehi::term::{Carrier, Op, Term};
use ukehi::Goal;

type Id = usize;
const TRUE: Id = 0;
const FALSE: Id = 1;
const BTRUE: Id = 2;
const BFALSE: Id = 3;
const MAX_NODES: usize = 4096;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Head {
    Atom(Term),
    Closure(Term),
    Binary(Op),
    Not,
    BNot,
    Neg,
    App,
    If,
    Proj(String),
    Record(Carrier, Vec<String>),
    Update(String),
    List(Carrier),
}

#[derive(Clone, PartialEq, Eq, Hash)]
struct Node(Head, Vec<Id>);
struct Terms {
    #[cfg(test)]
    originals: Option<Vec<Term>>,
    nodes: Vec<Node>,
    map: HashMap<Node, Id>,
    fuel: usize,
}

impl Terms {
    fn insert(&mut self, n: Node) -> Option<Id> {
        if let Some(id) = self.map.get(&n) {
            return Some(*id);
        }
        if self.nodes.len() >= MAX_NODES {
            return None;
        }
        let id = self.nodes.len();
        self.nodes.push(n.clone());
        self.map.insert(n, id);
        Some(id)
    }
    fn parse(&mut self, t: &Term, d: usize) -> Option<Id> {
        if d > 128 {
            return None;
        }
        self.fuel = self.fuel.checked_sub(1)?;
        let mut child = |t: &Term| self.parse(t, d + 1);
        let node = match t {
            Term::Infix(o, a, b) => Node(Head::Binary(*o), vec![child(a)?, child(b)?]),
            Term::Not(a) => Node(Head::Not, vec![child(a)?]),
            Term::BNot(a) => Node(Head::BNot, vec![child(a)?]),
            Term::Neg(a) => Node(Head::Neg, vec![child(a)?]),
            Term::Ite(c, a, b) | Term::CIte(_, c, a, b) => {
                Node(Head::If, vec![child(c)?, child(a)?, child(b)?])
            }
            Term::App(f, xs) => {
                let mut kids = vec![child(f)?];
                for x in xs {
                    kids.push(child(x)?);
                }
                Node(Head::App, kids)
            }
            Term::Proj(r, f) => Node(Head::Proj(f.clone()), vec![child(r)?]),
            Term::StructLit(c, fs) => Node(
                Head::Record(c.clone(), fs.iter().map(|(k, _)| k.clone()).collect()),
                fs.iter().map(|(_, x)| child(x)).collect::<Option<_>>()?,
            ),
            Term::StructUpdate(r, f, x) => {
                Node(Head::Update(f.clone()), vec![child(r)?, child(x)?])
            }
            Term::ListLit(c, xs) => Node(
                Head::List(c.clone()),
                xs.iter().map(child).collect::<Option<_>>()?,
            ),
            Term::Forall(..) | Term::Exists(..) | Term::Let(..) | Term::Match(..) => {
                closure::build(self, t, d).unwrap_or_else(|| Node(Head::Atom(t.clone()), vec![]))
            }
            _ => Node(Head::Atom(t.clone()), vec![]),
        };
        let id = self.insert(node)?;
        #[cfg(test)]
        if let Some(terms) = &mut self.originals {
            if id == terms.len() {
                terms.push(t.clone());
            }
        }
        Some(id)
    }
}

#[derive(Clone)]
struct Classes {
    parent: Vec<Id>,
    changed: bool,
}

impl Classes {
    fn root(&mut self, mut x: Id) -> Id {
        while self.parent[x] != x {
            self.parent[x] = self.parent[self.parent[x]];
            x = self.parent[x];
        }
        x
    }
    fn merge(&mut self, a: Id, b: Id) {
        let (a, b) = (self.root(a), self.root(b));
        if a != b {
            self.parent[a.max(b)] = a.min(b);
            self.changed = true;
        }
    }
    fn truth(&mut self, x: Id) -> Option<bool> {
        match self.root(x) {
            TRUE => Some(true),
            FALSE => Some(false),
            _ => None,
        }
    }
    fn assign(&mut self, x: Id, value: bool) {
        self.merge(x, if value { TRUE } else { FALSE });
    }
    // Enforce the complete truth table, including implications in either polarity.
    fn gate(&mut self, r: Id, a: Id, b: Id, op: Op) -> bool {
        let ids = [a, b, r];
        let mut mask = [0u8; 3];
        for av in [false, true] {
            for bv in [false, true] {
                let rv = match op {
                    Op::And => av && bv,
                    Op::Or => av || bv,
                    Op::Imp => !av || bv,
                    Op::Iff => av == bv,
                    _ => return false,
                };
                let vals = [av, bv, rv];
                if (0..3).any(|i| self.truth(ids[i]).is_some_and(|v| v != vals[i])) {
                    continue;
                }
                for i in 0..3 {
                    mask[i] |= 1u8 << u32::from(vals[i]);
                }
            }
        }
        for i in 0..3 {
            match mask[i] {
                0 => return false,
                1 => self.assign(ids[i], false),
                2 => self.assign(ids[i], true),
                _ => {}
            }
        }
        true
    }
}

fn rigid(t: &Term) -> bool {
    matches!(
        t,
        Term::True
            | Term::False
            | Term::BTrue
            | Term::BFalse
            | Term::Unit
            | Term::Int(_)
            | Term::Nat(_)
            | Term::NoneLit(_)
            | Term::Ctor { .. }
    )
}

enum Status {
    Impossible,
    Open(Option<Id>),
    Limit,
}

fn propagate(nodes: &[Node], cs: &mut Classes, work: &mut usize, order_work: &mut usize) -> Status {
    if *work < nodes.len() {
        return Status::Limit;
    }
    // Each signature borrows a disjoint slice. Its representatives must stay
    // fixed as later merges change the classes, until the next pass.
    let (compounds, edges) = nodes.iter().fold((0, 0), |(count, edges), Node(h, kids)| {
        (
            count + usize::from(!matches!(h, Head::Atom(_))),
            edges + kids.len(),
        )
    });
    let mut child_ids = vec![0; edges];
    let mut constants = vec![None; nodes.len()];
    let mut shapes = vec![None; nodes.len()];
    loop {
        let Some(remaining) = work.checked_sub(nodes.len()) else {
            return Status::Limit;
        };
        *work = remaining;
        cs.changed = false;
        let mut free = child_ids.as_mut_slice();
        let mut canonical = HashMap::with_capacity(compounds);
        constants.fill(None);
        shapes.fill(None);
        let mut splitting = None;
        for (id, Node(h, kids)) in nodes.iter().enumerate() {
            let root = cs.root(id);
            if let Head::Atom(t) = h {
                if rigid(t) && constants[root].replace(t).is_some_and(|old| old != t) {
                    return Status::Impossible;
                }
                continue;
            }
            let (children, rest) = free.split_at_mut(kids.len());
            free = rest;
            for (child, &kid) in children.iter_mut().zip(kids) {
                *child = cs.root(kid);
            }
            if matches!(
                h,
                Head::Binary(Op::Eq | Op::Ne | Op::Iff | Op::Add | Op::Mul | Op::And | Op::Or)
            ) {
                children.sort_unstable();
            }
            if let Some(other) = canonical.insert((h, &*children), id) {
                cs.merge(id, other);
            }
            if matches!(h, Head::Record(..) | Head::List(_) | Head::Update(_)) {
                shapes[root] = Some(&nodes[id]);
            }
        }
        // Class maps above use stable representatives. Rebuild them after merges.
        if cs.changed {
            continue;
        }
        for (id, Node(h, k)) in nodes.iter().enumerate() {
            let root = cs.root(id);
            let rep = |cs: &mut Classes, i: usize| cs.root(k[i]);
            match h {
                Head::Binary(op @ (Op::And | Op::Or | Op::Iff | Op::Imp)) => {
                    if !cs.gate(id, k[0], k[1], *op) {
                        return Status::Impossible;
                    }
                    if cs.truth(id).is_some()
                        && cs.truth(k[0]).is_none()
                        && cs.truth(k[1]).is_none()
                    {
                        splitting = Some(k[0]);
                    }
                }
                Head::Not => {
                    if let Some(v) = cs.truth(k[0]) {
                        cs.assign(id, !v);
                    }
                    if let Some(v) = cs.truth(id) {
                        cs.assign(k[0], !v);
                    }
                }
                Head::BNot => {
                    for (a, b) in [(id, k[0]), (k[0], id)] {
                        match cs.root(a) {
                            BTRUE => cs.merge(b, BFALSE),
                            BFALSE => cs.merge(b, BTRUE),
                            _ => {}
                        }
                    }
                }
                Head::Binary(op @ (Op::Eq | Op::Ne)) => {
                    let eq = *op == Op::Eq;
                    let (a, b) = (rep(cs, 0), rep(cs, 1));
                    if cs.truth(id) == Some(eq) {
                        cs.merge(a, b);
                    }
                    if a == b {
                        cs.assign(id, eq);
                    }
                    if let (Some(x), Some(y)) = (constants[a], constants[b]) {
                        cs.assign(id, (x == y) == eq);
                    }
                    if cs.truth(id) == Some(!eq) {
                        for (a, b) in [(a, b), (b, a)] {
                            match a {
                                TRUE => cs.assign(b, false),
                                FALSE => cs.assign(b, true),
                                BTRUE => cs.merge(b, BFALSE),
                                BFALSE => cs.merge(b, BTRUE),
                                _ => {}
                            }
                        }
                    }
                }
                Head::Binary(op @ (Op::Le | Op::Ge | Op::Lt | Op::Gt)) => {
                    let (a, b) = (rep(cs, 0), rep(cs, 1));
                    if a == b {
                        cs.assign(id, matches!(op, Op::Le | Op::Ge));
                    }
                    if let (Some(Term::Int(x)), Some(Term::Int(y))) = (constants[a], constants[b]) {
                        cs.assign(
                            id,
                            match op {
                                Op::Le => x <= y,
                                Op::Ge => x >= y,
                                Op::Lt => x < y,
                                _ => x > y,
                            },
                        );
                    }
                }
                Head::If => {
                    if let Some(v) = cs.truth(k[0]) {
                        cs.merge(id, k[if v { 1 } else { 2 }]);
                    } else if rep(cs, 1) == rep(cs, 2) {
                        cs.merge(id, k[1]);
                    } else if cs.truth(id).is_some() {
                        splitting = Some(k[0]);
                    }
                }
                Head::App => {
                    if let Head::Atom(Term::Const("decide" | "Makoto.toBool")) = &nodes[k[0]].0 {
                        if let [_, p] = k.as_slice() {
                            if let Some(value) = cs.truth(*p) {
                                cs.merge(id, if value { BTRUE } else { BFALSE });
                            }
                            match root {
                                BTRUE => cs.assign(*p, true),
                                BFALSE => cs.assign(*p, false),
                                _ => {}
                            }
                        }
                    }
                }
                Head::Proj(f) => {
                    if let Some(shape) = shapes[rep(cs, 0)] {
                        match shape {
                            Node(Head::Record(_, fs), vs) => {
                                if let Some(i) = fs.iter().position(|v| v == f) {
                                    cs.merge(id, vs[i]);
                                }
                            }
                            Node(Head::Update(key), vs) if key == f => cs.merge(id, vs[1]),
                            _ => {}
                        }
                    }
                }
                _ => {}
            }
        }
        if !cs.changed && *order_work > 0 && !order::propagate(nodes, cs, order_work) {
            return Status::Impossible;
        }
        if !cs.changed {
            return Status::Open(splitting);
        }
    }
}

fn refutes(
    nodes: &[Node],
    mut cs: Classes,
    depth: usize,
    work: &mut usize,
    order_work: &mut usize,
) -> bool {
    match propagate(nodes, &mut cs, work, order_work) {
        Status::Impossible => true,
        Status::Open(Some(p)) if depth < 8 => {
            let mut other = cs.clone();
            other.assign(p, false);
            cs.assign(p, true);
            refutes(nodes, cs, depth + 1, work, order_work)
                && refutes(nodes, other, depth + 1, work, order_work)
        }
        _ => false,
    }
}

pub(super) fn establish(g: &Goal) -> bool {
    check_goal(g, 0)
}
pub(super) fn ordered(g: &Goal) -> bool {
    check_goal(g, 6_000_000)
}
fn check_goal(g: &Goal, mut order_work: usize) -> bool {
    let Some((arena, cs)) = counterexample(g) else {
        return false;
    };
    refutes(&arena.nodes, cs, 0, &mut 250_000, &mut order_work)
}

fn counterexample(g: &Goal) -> Option<(Terms, Classes)> {
    let mut arena = Terms {
        #[cfg(test)]
        originals: super::audit::active().then(Vec::new),
        nodes: Vec::new(),
        map: HashMap::new(),
        fuel: 32_768,
    };
    for constant in [Term::True, Term::False, Term::BTrue, Term::BFalse] {
        arena.parse(&constant, 0);
    }
    let mut facts = vec![];
    let claim = arena.parse(&g.claim, 0)?;
    for h in &g.hyps {
        let p = arena.parse(&h.term, 0)?;
        facts.push(p);
    }
    let mut cs = Classes {
        parent: (0..arena.nodes.len()).collect(),
        changed: false,
    };
    cs.assign(claim, false);
    for p in facts {
        cs.assign(p, true);
    }
    Some((arena, cs))
}

#[cfg(test)]
mod tests {
    use super::*;
    use ukehi::term::{and, app1, eq, imp, infix, int, not, Bv};
    use ukehi::{GoalBinder, Hyp};

    #[test]
    fn signatures_preserve_order_arity_and_the_pass_budget() {
        let atom = |t| Node(Head::Atom(t), vec![]);
        let nodes = [
            atom(Term::True),
            atom(Term::False),
            atom(Term::BTrue),
            atom(Term::BFalse),
            atom(Term::Const("x")),
            atom(Term::Const("y")),
            Node(Head::Binary(Op::Add), vec![4, 5]),
            Node(Head::Binary(Op::Add), vec![5, 4]),
            Node(Head::Binary(Op::Sub), vec![4, 5]),
            Node(Head::Binary(Op::Sub), vec![5, 4]),
            Node(Head::App, vec![4, 6]),
            Node(Head::App, vec![4, 7]),
            Node(Head::App, vec![4, 7, 5]),
        ];
        let mut cs = Classes {
            parent: (0..nodes.len()).collect(),
            changed: false,
        };
        let mut work = 2 * nodes.len() - 1;
        assert!(matches!(
            propagate(&nodes, &mut cs, &mut work, &mut 0),
            Status::Limit
        ));
        assert_eq!(work, nodes.len() - 1);
        work += 1;
        assert!(matches!(
            propagate(&nodes, &mut cs, &mut work, &mut 0),
            Status::Open(None)
        ));
        assert_eq!(work, 0);
        assert_eq!(cs.root(6), cs.root(7));
        assert_ne!(cs.root(8), cs.root(9));
        assert_eq!(cs.root(10), cs.root(11));
        assert_ne!(cs.root(10), cs.root(12));
    }

    fn check(xs: Vec<Term>, c: Term) -> bool {
        establish(&Goal {
            binders: Vec::<GoalBinder>::new(),
            hyps: xs
                .into_iter()
                .map(|term| Hyp {
                    term,
                    origin: String::new(),
                })
                .collect(),
            claim: c,
        })
    }
    #[test]
    fn equality_flows_through_applications_under_the_actual_guard() {
        let a = Bv::new("a").var();
        let b = Bv::new("a").var();
        let cond = eq(a.clone(), int(3));
        let premise = imp(cond.clone(), eq(a.clone(), b.clone()));
        let claim = eq(app1("f", a), app1("f", b));
        assert!(check(vec![premise.clone(), cond], claim.clone()));
        assert!(!check(vec![premise], claim));
    }
    #[test]
    fn impossible_constructor_values_and_both_sides_of_a_conditional() {
        let x = Bv::new("x").var();
        let guard = eq(x.clone(), int(0));
        let y = Term::Ite(Box::new(guard.clone()), Box::new(int(3)), Box::new(int(4)));
        let alternatives = infix(Op::Or, eq(y.clone(), int(3)), eq(y.clone(), int(4)));
        assert!(check(
            vec![
                imp(guard.clone(), eq(y.clone(), int(3))),
                imp(not(guard.clone()), eq(y.clone(), int(4)))
            ],
            alternatives
        ));
        assert!(check(vec![not(guard.clone())], eq(y.clone(), int(4))));
        assert!(!check(vec![guard], eq(y, int(4))));
        assert!(!check(vec![], and(eq(x.clone(), int(3)), eq(x, int(4)))));
    }
}
