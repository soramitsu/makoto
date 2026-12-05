//! Close integer difference constraints between observed equality classes.
//! An edge y → x of cost c means x ≤ y + c. Paths add upper bounds,
//! so a negative cycle excludes a valuation. Equal opposite bounds of zero
//! justify merging two integer classes even inside opaque applications.
use super::{Classes, Head, Id, Node};
use std::collections::{BTreeMap, BTreeSet};
use ukehi::term::{Op, Term};

pub(super) fn propagate(nodes: &[Node], cs: &mut Classes, budget: &mut usize) -> bool {
    let zero = nodes.len();
    let mut ints = BTreeSet::from([zero]);
    let mut literals = BTreeMap::new();
    for (i, Node(h, k)) in nodes.iter().enumerate() {
        match h {
            Head::Atom(Term::Int(n)) => {
                if let Ok(n) = i128::try_from(n) {
                    ints.insert(cs.root(i));
                    literals.insert(cs.root(i), n);
                }
            }
            Head::Binary(
                Op::Le | Op::Lt | Op::Ge | Op::Gt | Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Mod,
            ) => {
                ints.extend(k.iter().map(|x| cs.root(*x)));
                if matches!(
                    h,
                    Head::Binary(Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Mod)
                ) {
                    ints.insert(cs.root(i));
                }
            }
            _ => {}
        }
    }
    let len = ints.len();
    if len > 64 || len < 2 {
        return true;
    }
    let Some(remaining) = budget.checked_sub(len * len * len) else {
        return true;
    };
    *budget = remaining;
    let idx: BTreeMap<_, _> = ints.into_iter().enumerate().map(|(i, v)| (v, i)).collect();
    let mut rows = vec![vec![None; len]; len];
    for (i, row) in rows.iter_mut().enumerate() {
        row[i] = Some(0i128);
    }
    let mut edge = |from: Id, to: Id, c: i128| {
        let v = &mut rows[idx[&from]][idx[&to]];
        *v = Some(v.map_or(c, |old| old.min(c)));
    };
    for (&i, &v) in &literals {
        edge(zero, i, v);
        if let Some(neg) = v.checked_neg() {
            edge(i, zero, neg);
        }
    }
    for (i, Node(h, k)) in nodes.iter().enumerate() {
        let Head::Binary(op) = h else {
            continue;
        };
        let (mut a, mut b) = (cs.root(k[0]), cs.root(k[1]));
        let r = cs.root(i);
        match op {
            Op::Le | Op::Lt | Op::Gt | Op::Ge => {
                let Some(yes) = cs.truth(i) else {
                    continue;
                };
                let strict = matches!(op, Op::Lt | Op::Gt);
                if matches!(op, Op::Gt | Op::Ge) {
                    std::mem::swap(&mut a, &mut b);
                }
                if !yes {
                    std::mem::swap(&mut a, &mut b);
                }
                edge(b, a, if strict == yes { -1 } else { 0 });
            }
            Op::Add | Op::Sub => {
                let pair = match op {
                    Op::Add => literals
                        .get(&b)
                        .map(|v| (a, *v))
                        .or_else(|| literals.get(&a).map(|v| (b, *v))),
                    _ => literals
                        .get(&b)
                        .and_then(|v| v.checked_neg())
                        .map(|v| (a, v)),
                };
                if let Some((base, offset)) = pair {
                    edge(base, r, offset);
                    if let Some(negative) = offset.checked_neg() {
                        edge(r, base, negative);
                    }
                }
            }
            _ => {}
        }
    }
    for k in 0..len {
        for i in 0..len {
            let Some(left) = rows[i][k] else {
                continue;
            };
            for j in 0..len {
                let Some(sum) = rows[k][j].and_then(|v| left.checked_add(v)) else {
                    continue;
                };
                rows[i][j] = Some(rows[i][j].map_or(sum, |v| v.min(sum)));
            }
            if rows[i][i].is_some_and(|n| n < 0) {
                return false;
            }
        }
    }
    // Collect implications using the unchanged equivalence classes, then merge.
    let mut joins = Vec::new();
    let at_most = |from: usize, to: usize, v: i128| rows[from][to].is_some_and(|c| c <= v);
    for (&x, &i) in &idx {
        if x == zero {
            continue;
        }
        for (&y, &j) in idx.range(..x) {
            if at_most(j, i, 0) && at_most(i, j, 0) {
                joins.push((x, y));
            }
        }
    }
    for (i, Node(h, k)) in nodes.iter().enumerate() {
        let Head::Binary(op @ (Op::Le | Op::Lt | Op::Ge | Op::Gt | Op::Eq | Op::Ne)) = h else {
            continue;
        };
        let (Some(&mut_a), Some(&mut_b)) = (idx.get(&cs.root(k[0])), idx.get(&cs.root(k[1])))
        else {
            continue;
        };
        let (mut a, mut b) = (mut_a, mut_b);
        if matches!(op, Op::Gt | Op::Ge) {
            std::mem::swap(&mut a, &mut b);
        }
        let (yes, no) = match op {
            Op::Le | Op::Ge => (at_most(b, a, 0), at_most(a, b, -1)),
            Op::Lt | Op::Gt => (at_most(b, a, -1), at_most(a, b, 0)),
            Op::Eq | Op::Ne => {
                let eq = at_most(b, a, 0) && at_most(a, b, 0);
                let ne = at_most(a, b, -1) || at_most(b, a, -1);
                if *op == Op::Eq {
                    (eq, ne)
                } else {
                    (ne, eq)
                }
            }
            _ => unreachable!(),
        };
        if yes || no {
            joins.push((i, if yes { super::TRUE } else { super::FALSE }));
        }
    }
    for (a, b) in joins {
        cs.merge(a, b);
    }
    true
}

#[cfg(test)]
mod tests {
    use super::super::ordered;
    use ukehi::term::{app1, eq, infix, int, le, lt, Bv, Op};
    use ukehi::{Goal, Hyp};
    #[test]
    fn equality_at_zero_distance_keeps_strict_integer_endpoints() {
        let x = Bv::new("x").var();
        let y = Bv::new("y").var();
        let mut g = Goal {
            binders: vec![],
            hyps: vec![],
            claim: eq(app1("f", x.clone()), app1("f", y.clone())),
        };
        g.hyps.push(Hyp {
            origin: String::new(),
            term: lt(x.clone(), infix(Op::Add, y.clone(), int(1))),
        });
        g.hyps.push(Hyp {
            origin: String::new(),
            term: le(y.clone(), x.clone()),
        });
        assert!(ordered(&g));
        g.hyps[0].term = le(x.clone(), infix(Op::Add, y.clone(), int(1)));
        assert!(!ordered(&g));
        g.hyps.push(Hyp {
            origin: String::new(),
            term: eq(x.clone(), int(i128::MAX)),
        });
        g.hyps.push(Hyp {
            origin: String::new(),
            term: eq(y, int(i128::MAX - 1)),
        });
        assert!(!ordered(&g));
    }
}
