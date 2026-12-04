//! Index arithmetic proposes links between observations on the same array.
//! Each link retains the original integer equality as a verifier obligation.
use super::{app, observations::Graph, R};
use std::collections::HashMap;
use ukehi::term::{eq, int, Op, Term};
use ukehi::Goal;

type IndexSum = (i128, HashMap<Term, i128>);
struct Observation<'a> {
    list: &'a Term,
    index: &'a Term,
    read: &'a Term,
    sum: IndexSum,
}

fn shape(t: &Term, zeros: &[Term]) -> Option<IndexSum> {
    let mut work = vec![(t, 1i128)];
    let mut atoms = HashMap::<Term, i128>::new();
    let mut constant = 0i128;
    let mut steps = 0;
    while let Some((x, sign)) = work.pop() {
        steps += 1;
        if steps > 192 {
            return None;
        }
        if zeros.contains(x) {
            continue;
        }
        match x {
            Term::Infix(Op::Add, a, b) => {
                work.push((a, sign));
                work.push((b, sign));
            }
            Term::Infix(Op::Sub, a, b) => {
                work.push((a, sign));
                work.push((b, -sign));
            }
            Term::Neg(x) => work.push((x, -sign)),
            Term::Int(k) => {
                constant = constant.checked_add(i128::try_from(k).ok()?.checked_mul(sign)?)?
            }
            _ => *atoms.entry(x.clone()).or_default() += sign,
        }
    }
    atoms.retain(|_, v| *v != 0);
    Some((constant, atoms))
}

pub(super) fn same_sum(a: &Term, b: &Term) -> bool {
    let (Ok(a), Ok(b)) = (
        super::observations::norm(a.clone()),
        super::observations::norm(b.clone()),
    ) else {
        return false;
    };
    shape(&a, &[])
        .zip(shape(&b, &[]))
        .is_some_and(|(x, y)| x == y)
}

pub(super) fn bridge(g: &Goal, list: &[Term], graph: &mut Graph) -> R<()> {
    let mut zeros = Vec::new();
    for h in &g.hyps {
        let pair = match &h.term {
            Term::Infix(Op::Eq, a, b) => Some((a, b)),
            Term::Not(x) => match x.as_ref() {
                Term::Infix(Op::Ne, a, b) => Some((a, b)),
                _ => None,
            },
            _ => None,
        };
        if let Some((a, b)) = pair {
            let zero = int(0);
            let t = if a.as_ref() == &zero {
                b
            } else if b.as_ref() == &zero {
                a
            } else {
                continue;
            };
            if zeros.len() < 32 {
                zeros.push(super::observations::norm((**t).clone())?);
            }
        }
    }
    let mut groups = Vec::<Observation>::new();
    for read in list.iter().take(256) {
        let Some([s, i]) = app(read, "Makoto.Seq.get") else {
            continue;
        };
        let Some(key) = shape(i, &zeros) else {
            continue;
        };
        if let Some(first) = groups.iter().find(|o| o.list == s && o.sum == key) {
            if first.index != i {
                graph.add(
                    first.read.clone(),
                    read.clone(),
                    vec![eq(first.index.clone(), i.clone())],
                )?;
            }
        } else {
            groups.push(Observation {
                list: s,
                sum: key,
                read,
                index: i,
            });
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::native_proof::{kernel, search};
    use ukehi::term::{and, imp, infix, le, lt, seq_get, Bv, Carrier};
    use ukehi::{DefinitionBodies, GoalBinder, Hyp};
    #[test]
    fn shifted_reads_require_the_whole_copied_range_and_the_correct_index() {
        let orig = Bv::new("old");
        let dst = Bv::new("next");
        let from = Bv::new("from");
        let delta = Bv::new("delta");
        let j = Bv::new("j");
        let q = Bv::new("q");
        let add = |a, b| infix(Op::Add, a, b);
        let at = add(from.var(), q.var());
        for (last, wrong, expected) in [(5, 0, true), (4, 0, false), (5, 1, false)] {
            let invariant = Term::Forall(
                j.clone(),
                Carrier::Int,
                Box::new(imp(
                    and(
                        le(from.var(), j.var()),
                        lt(j.var(), add(from.var(), int(last))),
                    ),
                    eq(
                        seq_get(dst.var(), add(j.var(), delta.var())),
                        seq_get(orig.var(), j.var()),
                    ),
                )),
            );
            let required = Term::Forall(
                q.clone(),
                Carrier::Int,
                Box::new(imp(
                    and(le(int(0), q.var()), lt(q.var(), int(5))),
                    eq(
                        seq_get(
                            dst.var(),
                            add(add(delta.var(), from.var()), add(q.var(), int(wrong))),
                        ),
                        seq_get(orig.var(), at.clone()),
                    ),
                )),
            );
            let g = Goal {
                binders: [
                    (&orig, Carrier::List(Box::new(Carrier::Int))),
                    (&dst, Carrier::List(Box::new(Carrier::Int))),
                    (&from, Carrier::Int),
                    (&delta, Carrier::Int),
                ]
                .into_iter()
                .map(|(v, carrier)| GoalBinder {
                    bv: v.clone(),
                    carrier,
                    source: String::new(),
                })
                .collect(),
                hyps: vec![Hyp {
                    term: invariant,
                    origin: String::new(),
                }],
                claim: required,
            };
            let ok = super::super::observations::shift(g, &DefinitionBodies::default()).is_ok_and(
                |rs| {
                    rs.iter()
                        .all(|r| search::refute(r).is_some_and(|w| kernel::check(r, &w).unwrap()))
                },
            );
            assert_eq!(ok, expected, "{last}/{wrong}");
        }
    }
}
