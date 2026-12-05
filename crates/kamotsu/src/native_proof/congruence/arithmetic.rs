//! Combine positive arithmetic information with propositional and first-order
//! equality propagation. Every potentially consistent path returns actual
//! inequalities for the same valuation of the integer equivalence classes.
use super::{counterexample, propagate, Classes, Head, Id, Node, Status};
use crate::native_proof::{search, Branches};
use std::collections::{BTreeMap, BTreeSet};
use ukehi::term::{Carrier, Op, Term};
use ukehi::{DefinitionBodies, Goal};

const LIMIT: &str = "native proof limit: arithmetic equality classes";
type Matrix = Vec<Vec<i128>>;

struct Rows {
    literals: BTreeMap<Id, i128>,
    columns: BTreeMap<Id, usize>,
    rows: Matrix,
}
impl Rows {
    fn row(&self, constant: i128, terms: &[(Id, i128)]) -> Option<Vec<i128>> {
        let mut row = vec![0i128; self.columns.len() + 1];
        row[0] = constant;
        for &(i, w) in terms {
            if let Some(v) = self.literals.get(&i) {
                row[0] = row[0].checked_add(v.checked_mul(w)?)?;
            } else {
                let c = *self.columns.get(&i)?;
                row[c] = row[c].checked_add(w)?;
            }
        }
        Some(row)
    }
    fn add(&mut self, constant: i128, terms: &[(Id, i128)], equality: bool) -> Option<()> {
        let row = self.row(constant, terms)?;
        let mut put = |row: Vec<i128>| {
            if (row[0] < 0 || row[1..].iter().any(|&a| a != 0)) && !self.rows.contains(&row) {
                self.rows.push(row);
            }
        };
        if equality {
            let neg = row
                .iter()
                .map(|&v| v.checked_neg())
                .collect::<Option<Vec<_>>>()?;
            put(neg);
        }
        put(row);
        (self.rows.len() <= 224).then_some(())
    }
}
struct Types<'a> {
    scope: BTreeSet<ukehi::term::Bid>,
    defs: &'a DefinitionBodies,
}
fn extract(
    nodes: &[Node],
    cs: &mut Classes,
    types: &Types,
    merge_equalities: bool,
    #[cfg(test)] source: Option<(&Goal, &[Term])>,
) -> Option<Branches> {
    let reps: Vec<_> = (0..nodes.len()).map(|i| cs.root(i)).collect();
    let mut ints = BTreeSet::new();
    let mut literals = BTreeMap::new();
    for (i, Node(h, k)) in nodes.iter().enumerate() {
        let int = match h {
            Head::Atom(Term::Var(v)) => types.scope.contains(v),
            Head::Atom(Term::Int(n)) => {
                literals.insert(reps[i], i128::try_from(n).ok()?);
                true
            }
            Head::App => match &nodes[k[0]].0 {
                Head::Atom(Term::Const("Makoto.Seq.len" | "Int.tdiv" | "Int.tmod")) => true,
                Head::Atom(Term::SpecFn { module, name }) => types
                    .defs
                    .datatypes()
                    .signature(module, name)
                    .is_some_and(|(_, c)| *c == Carrier::Int),
                _ => false,
            },
            _ => false,
        };
        if int {
            ints.insert(reps[i]);
        }
    }
    for _ in 0..8 {
        let count = ints.len();
        for (i, Node(h, k)) in nodes.iter().enumerate() {
            let arithmetic = matches!(
                h,
                Head::Neg | Head::Binary(Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Mod)
            );
            let comparison = matches!(
                h,
                Head::Binary(Op::Le | Op::Lt | Op::Ge | Op::Gt | Op::Eq | Op::Ne)
            );
            if (arithmetic || comparison)
                && (arithmetic && ints.contains(&reps[i])
                    || k.iter().any(|&j| ints.contains(&reps[j])))
            {
                ints.extend(k.iter().map(|&j| reps[j]));
                if arithmetic {
                    ints.insert(reps[i]);
                }
            }
        }
        if ints.len() == count {
            break;
        }
    }
    let columns: BTreeMap<_, _> = ints
        .iter()
        .filter(|x| !literals.contains_key(x))
        .enumerate()
        .map(|(i, &x)| (x, i + 1))
        .collect();
    if columns.len() > 112 {
        return None;
    }
    let mut p = Rows {
        rows: vec![],
        literals,
        columns,
    };
    let mut quotients = BTreeMap::new();
    let mut distinct = Vec::new();
    for (i, Node(h, k)) in nodes.iter().enumerate() {
        if matches!(h, Head::Binary(Op::Div)) && ints.contains(&reps[i]) {
            quotients.insert((reps[k[0]], reps[k[1]]), reps[i]);
        }
    }
    for (i, Node(h, k)) in nodes.iter().enumerate() {
        let z = reps[i];
        if matches!(h, Head::Neg) && ints.contains(&z) {
            p.add(0, &[(z, 1), (reps[k[0]], 1)], true)?;
        }
        let Head::Binary(op) = h else { continue };
        let (a, b) = (reps[k[0]], reps[k[1]]);
        if !ints.contains(&a) || !ints.contains(&b) {
            continue;
        }
        match op {
            Op::Add => p.add(0, &[(z, 1), (a, -1), (b, -1)], true)?,
            Op::Sub => p.add(0, &[(z, 1), (a, -1), (b, 1)], true)?,
            Op::Mul => {
                if let Some((v, x)) = p
                    .literals
                    .get(&a)
                    .map(|&n| (n, b))
                    .or_else(|| p.literals.get(&b).map(|&n| (n, a)))
                {
                    p.add(0, &[(x, v), (z, -1)], true)?;
                }
            }
            Op::Div | Op::Mod => {
                let Some(&d) = p.literals.get(&b).filter(|&&d| d > 0) else {
                    continue;
                };
                if *op == Op::Div {
                    p.add(0, &[(a, 1), (z, -d)], false)?;
                    p.add(d - 1, &[(a, -1), (z, d)], false)?;
                } else {
                    p.add(0, &[(z, 1)], false)?;
                    p.add(d - 1, &[(z, -1)], false)?;
                    if let Some(&q) = quotients.get(&(a, b)) {
                        p.add(0, &[(a, 1), (z, -1), (q, -d)], true)?;
                    }
                }
            }
            Op::Eq | Op::Ne if cs.truth(i) == Some(*op == Op::Ne) && distinct.len() < 3 => {
                distinct.push((
                    p.row(-1, &[(a, -1), (b, 1)])?,
                    p.row(-1, &[(b, -1), (a, 1)])?,
                ));
            }
            Op::Le | Op::Lt | Op::Ge | Op::Gt => {
                let Some(yes) = cs.truth(i) else {
                    continue;
                };
                let (mut low, mut high) = if matches!(op, Op::Ge | Op::Gt) {
                    (b, a)
                } else {
                    (a, b)
                };
                if !yes {
                    std::mem::swap(&mut low, &mut high);
                }
                let strict = matches!(op, Op::Lt | Op::Gt) == yes;
                p.add(-i128::from(strict), &[(low, -1), (high, 1)], false)?;
            }
            _ => {}
        }
    }
    if merge_equalities && super::linear_equalities::propagate(cs, &p.columns, &p.literals, &p.rows)
    {
        return None;
    }
    // In a counterexample an integer disequality has one of the two
    // strict orders. A successful proof must refute both signs.
    let mut unresolved = vec![p.rows];
    let mut closed = Vec::new();
    for pair in distinct {
        let mut parts = Vec::new();
        for m in unresolved {
            if search::refute(&m).is_some() {
                closed.push(m);
                continue;
            }
            let mut other = m.clone();
            let mut m = m;
            m.push(pair.0.clone());
            other.push(pair.1.clone());
            parts.push(m);
            parts.push(other);
        }
        unresolved = parts;
    }
    if !unresolved.iter().all(|m| search::refute(m).is_some()) {
        return None;
    }
    closed.extend(unresolved);
    #[cfg(test)]
    if let Some((goal, terms)) = source {
        let edges: Vec<_> = nodes.iter().map(|node| node.1.as_slice()).collect();
        crate::native_proof::audit::classes(goal, terms, &edges, &reps, &p.columns, &closed);
    }
    Some(closed)
}

pub(in crate::native_proof) fn matrices(
    g: &Goal,
    defs: &DefinitionBodies,
) -> Result<(Branches, Option<String>), String> {
    solve(g, defs, false)
}
pub(in crate::native_proof) fn affine_classes(
    g: &Goal,
    defs: &DefinitionBodies,
) -> Result<(Branches, Option<String>), String> {
    solve(g, defs, true)
}
fn solve(
    g: &Goal,
    defs: &DefinitionBodies,
    merge_equalities: bool,
) -> Result<(Branches, Option<String>), String> {
    let (arena, cs) = counterexample(g).ok_or(LIMIT)?;
    let types = Types {
        scope: g
            .binders
            .iter()
            .filter(|b| b.carrier == Carrier::Int)
            .map(|b| b.bv.id)
            .collect(),
        defs,
    };
    let mut pending = vec![(cs, 0)];
    let mut cases = Vec::new();
    let mut work = 320_000;
    let mut order_work = 1_000_000;
    while let Some((mut cs, depth)) = pending.pop() {
        if cases.len() + pending.len() >= 32 {
            return Err(LIMIT.into());
        }
        match propagate(&arena.nodes, &mut cs, &mut work, &mut order_work) {
            Status::Impossible => cases.push(vec![vec![-1]]),
            Status::Open(split) => {
                cs.changed = false;
                let m = extract(
                    &arena.nodes,
                    &mut cs,
                    &types,
                    merge_equalities,
                    #[cfg(test)]
                    arena.originals.as_deref().map(|terms| (g, terms)),
                );
                if cs.changed {
                    pending.push((cs, depth));
                    continue;
                }
                // The search result only chooses where to stop splitting.
                // Serialized evidence must refute the entire emitted matrix.
                if let Some(rows) = m {
                    if cases.len() + rows.len() > 32 {
                        return Err(LIMIT.into());
                    }
                    cases.extend(rows);
                    continue;
                }
                let p = split.filter(|_| depth < 6).ok_or(LIMIT)?;
                let mut other = cs.clone();
                other.assign(p, false);
                cs.assign(p, true);
                pending.push((other, depth + 1));
                pending.push((cs, depth + 1));
            }
            Status::Limit => return Err(LIMIT.into()),
        }
    }
    Ok((cases, None))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::native_proof::kernel;
    use ukehi::term::{and, eq, infix, int, le, Bv};
    use ukehi::{GoalBinder, Hyp};
    #[test]
    fn the_quotient_and_remainder_rows_preserve_signed_euclidean_inputs() {
        let x = Bv::new("x");
        let q = Bv::new("q");
        let r = Bv::new("r");
        let result = infix(Op::Add, infix(Op::Mul, int(3), q.var()), r.var());
        let h = |term| Hyp {
            term,
            origin: String::new(),
        };
        let g = Goal {
            binders: [&x, &q, &r]
                .iter()
                .map(|v| GoalBinder {
                    bv: (**v).clone(),
                    carrier: Carrier::Int,
                    source: String::new(),
                })
                .collect(),
            hyps: vec![
                h(eq(q.var(), infix(Op::Div, x.var(), int(3)))),
                h(eq(r.var(), infix(Op::Mod, x.var(), int(3)))),
            ],
            claim: eq(result.clone(), x.var()),
        };
        let defs = DefinitionBodies::default();
        for claim in [
            g.claim.clone(),
            and(le(int(0), r.var()), le(r.var(), int(2))),
        ] {
            let mut g = g.clone();
            g.claim = claim;
            let (cases, _) = matrices(&g, &defs).unwrap();
            assert!(!cases.is_empty());
            for rows in &cases {
                let w = search::refute(rows).unwrap();
                assert!(kernel::check(rows, &w).unwrap());
                assert!(!kernel::check(rows, &vec![0; rows.len()]).unwrap());
            }
        }
        for claim in [
            eq(result, infix(Op::Add, x.var(), int(1))),
            le(r.var(), int(1)),
            le(int(0), q.var()),
        ] {
            let mut g = g.clone();
            g.claim = claim;
            assert!(matrices(&g, &defs).is_err());
        }
    }
}
