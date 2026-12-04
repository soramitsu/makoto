//! Transport a pure call across a checked range of equal reads. Ranges and
//! fixed observations come from the actual admitted declaration.
use super::{bounded, case, packed, read_chain, R};
use crate::native_proof::{cases::closed_outer, congruence, Branches};
use std::collections::BTreeSet;
use ukehi::term::{and, eq, imp, int, le, lt, seq_get, seq_len, Bv, Carrier, Op, Term};
use ukehi::{DefinitionBodies, Goal};

#[cfg(test)]
mod audit;
pub(in crate::native_proof) mod value;

const NO: &str = "no matching read footprint";
fn check(g: &Goal, claim: Term, defs: &DefinitionBodies) -> R<Branches> {
    let mut next = g.clone();
    next.claim = claim;
    if next.hyps.iter().any(|h| h.term == next.claim) || congruence::ordered(&next) {
        return Ok(vec![vec![vec![-1]]]);
    }
    Ok(case(&next, defs)?.0)
}

fn shifted(
    g: &Goal,
    defs: &DefinitionBodies,
    x: &[Term],
    y: &[Term],
    fp: &ukehi::FoldFootprint,
) -> R<Branches> {
    let ([xs, a, b], [ys, c, d]) = (x, y) else {
        return Err(NO.into());
    };
    let plus = |a: &Term, j: &Bv| {
        if *a == int(0) {
            j.var()
        } else {
            ukehi::term::infix(Op::Add, a.clone(), j.var())
        }
    };
    let width = |a: &Term, b: &Term| ukehi::term::infix(Op::Sub, b.clone(), a.clone());
    // The call can use a different SSA name for the base than the endpoint
    // and the loop invariant do. Use the endpoint's spelling only when
    // equality follows in the original context, independently of the fold.
    let interval = |base: &Term, end: &Term| {
        if let Term::Infix(Op::Add, left, right) = end {
            for (candidate, length) in [(left, right), (right, left)] {
                if base == candidate.as_ref()
                    || congruence::establish(&Goal {
                        claim: eq(base.clone(), (**candidate).clone()),
                        ..g.clone()
                    })
                {
                    return ((**candidate).clone(), (**length).clone());
                }
            }
        }
        (
            base.clone(),
            if *base == int(0) {
                end.clone()
            } else {
                width(base, end)
            },
        )
    };
    let (a, left_span) = interval(a, b);
    let (c, span) = interval(c, d);
    let mut rows = Vec::new();
    let mut sub = g.clone();
    for t in [
        le(int(0), a.clone()),
        le(a.clone(), b.clone()),
        le(b.clone(), seq_len(xs.clone())),
        le(int(0), c.clone()),
        le(c.clone(), d.clone()),
        le(d.clone(), seq_len(ys.clone())),
        eq(left_span, span.clone()),
    ] {
        let guard = Goal {
            claim: t,
            ..g.clone()
        };
        if congruence::ordered(&guard) {
            rows.push(vec![vec![-1]]);
        } else if let Ok((proof, _)) = congruence::arithmetic::affine_classes(&guard, defs) {
            rows.extend(proof);
        } else {
            rows.extend(super::accepted::scalar_rows(&guard, defs)?);
        }
        // Every row for this guard is part of the same certificate. Its
        // conclusion is therefore available to the later per-cell argument.
        sub.hyps.push(ukehi::Hyp {
            term: guard.claim,
            origin: "verified fold interval".into(),
        });
    }
    for s in [xs, ys] {
        for (lo, hi) in &fp.element_ranges {
            if !g
                .hyps
                .iter()
                .filter_map(|h| ukehi::element_range(&h.term))
                .any(|(t, l, h)| t == s && *lo <= l && h <= *hi)
            {
                return Err(NO.into());
            }
        }
    }
    let j = Bv::new("relative_index");
    let cells = eq(
        seq_get(xs.clone(), plus(&a, &j)),
        seq_get(ys.clone(), plus(&c, &j)),
    );
    sub.claim = Term::Forall(
        j.clone(),
        Carrier::Int,
        Box::new(imp(and(le(int(0), j.var()), lt(j.var(), span)), cells)),
    );
    rows.extend(super::observations::shift(sub, defs)?);
    Ok(rows)
}

pub(super) fn same(g: &Goal, defs: &DefinitionBodies, a: &Term, b: &Term) -> R<Branches> {
    let (Term::App(f, x), Term::App(h, y)) = (a, b) else {
        return Err(NO.into());
    };
    let Term::SpecFn { module, name } = f.as_ref() else {
        return Err(NO.into());
    };
    if f != h || x.len() != y.len() || x.len() > 8 || x == y {
        return Err(NO.into());
    }
    let (params, _) = defs.datatypes().signature(module, name).ok_or(NO)?;
    let p = params
        .iter()
        .enumerate()
        .position(|(k, t)| {
            x.get(k) != y.get(k) && matches!(t,Carrier::List(inner) if **inner==Carrier::Int)
        })
        .ok_or(NO)?;
    if x.len() != params.len() {
        return Err(NO.into());
    }
    let outer: BTreeSet<_> = g.binders.iter().map(|v| v.bv.id).collect();
    if ![a, b]
        .into_iter()
        .all(|t| closed_outer(t, &outer, None, &mut 256))
    {
        return Err(NO.into());
    }
    if let Some(fp) = defs.fold_footprint(module, name) {
        if fp.shifted
            && p == fp.list
            && x[fp.start] != y[fp.start]
            && !congruence::establish(&Goal {
                claim: eq(x[fp.start].clone(), y[fp.start].clone()),
                ..g.clone()
            })
        {
            return shifted(g, defs, x, y, &fp);
        }
    }
    let left = &x[p];
    let right = &y[p];
    let mut guards = vec![eq(seq_len(left.clone()), seq_len(right.clone()))];
    for (k, (v, w)) in x.iter().zip(y).enumerate() {
        if k != p && v != w {
            guards.push(eq(v.clone(), w.clone()));
        }
    }
    let read = |i: Term| eq(seq_get(left.clone(), i.clone()), seq_get(right.clone(), i));
    let mut observations = Vec::new();
    let ranges = if let Some(fp) = defs.fold_footprint(module, name) {
        if fp.list != p {
            return Err(NO.into());
        }
        let start = x[fp.start].clone();
        let end = x[fp.end].clone();
        guards.extend([
            le(int(0), start.clone()),
            le(start.clone(), end.clone()),
            le(end.clone(), seq_len(left.clone())),
        ]);
        let j = Bv::new("fold_index");
        let interval = and(le(start, j.var()), lt(j.var(), end));
        observations.push(Term::Forall(
            j.clone(),
            Carrier::Int,
            Box::new(imp(interval, read(j.var()))),
        ));
        fp.element_ranges
    } else if let Some(ranges) = defs.fixed_width_ranges(module, name) {
        if p != 0 || x.len() != 3 {
            return Err(NO.into());
        }
        let end = ukehi::term::infix(Op::Add, x[1].clone(), x[2].clone());
        guards.extend([
            le(int(0), x[1].clone()),
            le(int(0), x[2].clone()),
            le(end.clone(), seq_len(left.clone())),
        ]);
        let j = Bv::new("word_index");
        let interval = and(le(x[1].clone(), j.var()), lt(j.var(), end));
        observations.push(Term::Forall(
            j.clone(),
            Carrier::Int,
            Box::new(imp(interval, read(j.var()))),
        ));
        ranges
    } else if let Some(start) = defs.uniform_read_window(module, name) {
        if p != 0 || x.len() != 2 {
            return Err(NO.into());
        }
        let j = Bv::new("required_cell");
        let interval = and(le(int(start), j.var()), lt(j.var(), x[1].clone()));
        observations.push(Term::Forall(
            j.clone(),
            Carrier::Int,
            Box::new(imp(interval, read(j.var()))),
        ));
        BTreeSet::new()
    } else {
        // An unknown additional argument in the finite interpreter ranges
        // over all equal values and cannot contribute an untracked list read.
        let fp = defs.list_footprint(module, name, x, p).ok_or(NO)?;
        if fp.indices.len() > 48 {
            return Err(NO.into());
        }
        observations.extend(fp.indices.into_iter().map(|j| read(int(j))));
        fp.element_ranges
    };
    for s in [left, right] {
        for (lo, hi) in &ranges {
            if !g
                .hyps
                .iter()
                .filter_map(|h| ukehi::element_range(&h.term))
                .any(|(list, min, max)| list == s && *lo <= min && max <= *hi)
            {
                return Err(NO.into());
            }
        }
    }
    let mut keep = Vec::new();
    for c in guards {
        packed::require(c, g, &mut keep)?;
    }
    let mut rows = Vec::new();
    for c in keep {
        rows.extend(check(g, c, defs)?);
    }
    for c in observations {
        let mut q = g.clone();
        q.claim = c;
        let (conditions, _) = read_chain::conditions(&q, defs)?;
        let mut todo = vec![conditions.claim.clone()];
        while let Some(p) = todo.pop() {
            if let Term::Infix(Op::And, a, b) = p {
                todo.push(*b);
                todo.push(*a);
            } else {
                rows.extend(check(&conditions, p, defs)?);
            }
        }
        if rows.len() > 512 {
            return Err(NO.into());
        }
    }
    if rows.is_empty() {
        rows.push(vec![vec![-1]]);
    }
    Ok(rows)
}
pub(in crate::native_proof) fn matrices(
    g: &Goal,
    defs: &DefinitionBodies,
) -> R<(Branches, Option<String>)> {
    let mut fuel = 65536;
    if g.binders.len() > 256
        || g.hyps.len() > 256
        || !bounded(&g.claim, &mut fuel, 0)
        || !g.hyps.iter().all(|x| bounded(&x.term, &mut fuel, 0))
    {
        return Err(NO.into());
    }
    let Term::Infix(Op::Eq | Op::Iff, a, b) = &g.claim else {
        return Err(NO.into());
    };
    Ok((same(g, defs, a, b)?, None))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::native_proof::{kernel, search};
    use ukehi::term::{app, infix};
    use ukehi::{GoalBinder, Hyp};
    const SRC: &str = r#"spec fn fold(s:Seq<u8>,a:int,b:int)->int
        requires 0<=a<=b<=s.len()
        decreases b-a
    {if b==a {0} else {fold(s,a,b-1)+(s[b-1] as int)}}"#;
    fn table(s: &str) -> DefinitionBodies {
        let p = makoto_front::check_package(
            &[
                ("src/main.mkt", b"fn main() {}"),
                ("src/main.spec.mkt", s.as_bytes()),
            ],
            &makoto_front::Options {
                granted: None,
                package: "slices".into(),
            },
        )
        .unwrap();
        DefinitionBodies::from_program(&p.program).unwrap()
    }
    #[test]
    fn every_observed_byte_and_the_regenerated_domain_must_be_covered() {
        let source = Bv::new("s");
        let dest = Bv::new("r");
        let j = Bv::new("j");
        let end = Bv::new("end");
        let list = Carrier::List(Box::new(Carrier::Int));
        let wf = |s: &Bv| {
            let c = seq_get(s.var(), j.var());
            Term::Forall(
                j.clone(),
                Carrier::Int,
                Box::new(imp(
                    le(int(0), j.var()),
                    imp(
                        lt(j.var(), seq_len(s.var())),
                        and(le(int(0), c.clone()), le(c, int(255))),
                    ),
                )),
            )
        };
        let called = |s: &Bv| {
            app(
                Term::SpecFn {
                    module: "main".into(),
                    name: "fold".into(),
                },
                vec![s.var(), int(1), end.var()],
            )
        };
        for (offset, range, mutate, valid) in [
            (1, true, false, true),
            (2, true, false, false),
            (1, false, false, false),
            (1, true, true, false),
        ] {
            let spec = if mutate {
                SRC.replace("s[b-1]", "s[0]")
            } else {
                SRC.to_string()
            };
            let defs = table(&spec);
            assert_eq!(defs.fold_footprint("main", "fold").is_some(), !mutate);
            let agree = Term::Forall(
                j.clone(),
                Carrier::Int,
                Box::new(imp(
                    and(le(int(offset), j.var()), lt(j.var(), end.var())),
                    eq(seq_get(source.var(), j.var()), seq_get(dest.var(), j.var())),
                )),
            );
            let mut premises = vec![
                le(int(1), end.var()),
                le(end.var(), seq_len(source.var())),
                eq(seq_len(source.var()), seq_len(dest.var())),
                wf(&source),
                agree,
            ];
            if range {
                premises.push(wf(&dest));
            }
            let g = Goal {
                binders: vec![
                    (&source, list.clone()),
                    (&dest, list.clone()),
                    (&end, Carrier::Int),
                ]
                .into_iter()
                .map(|(b, c)| GoalBinder {
                    bv: b.clone(),
                    carrier: c,
                    source: String::new(),
                })
                .collect(),
                hyps: premises
                    .into_iter()
                    .map(|term| Hyp {
                        term,
                        origin: String::new(),
                    })
                    .collect(),
                claim: infix(Op::Eq, called(&source), called(&dest)),
            };
            let result = matrices(&g, &defs);
            let accepted = result.as_ref().is_ok_and(|(rs, _)| {
                rs.iter()
                    .all(|r| search::refute(r).is_some_and(|w| kernel::check(r, &w).unwrap()))
            });
            assert_eq!(accepted, valid, "{offset} {range} {mutate}: {result:?}");
        }
    }
}

// Positive equations provide candidate source calls. Reading an occurrence
// supplies no equality by itself. Each replacement requires the entire
// regenerated footprint proof above, independently of the enclosing formula.
pub(super) fn rewrite(g: &Goal, target: &mut Term, defs: &DefinitionBodies) -> R<Branches> {
    let mut sources = Vec::new();
    for h in &g.hyps {
        super::walk(
            &h.term,
            |t| {
                if sources.len() < 96
                    && matches!(t,Term::App(f,_) if matches!(f.as_ref(),Term::SpecFn{..}))
                    && !sources.contains(&t)
                {
                    sources.push(t);
                }
            },
            192,
        );
    }
    fn visit(
        g: &Goal,
        t: &mut Term,
        defs: &DefinitionBodies,
        sources: &[&Term],
        rows: &mut Branches,
        left: &mut usize,
    ) -> R<()> {
        *left = left.checked_sub(1).ok_or(NO)?;
        match t {
            Term::Infix(_, a, b) => {
                visit(g, a, defs, sources, rows, left)?;
                visit(g, b, defs, sources, rows, left)?;
            }
            Term::Not(x) | Term::BNot(x) | Term::Neg(x) | Term::Proj(x, _) => {
                visit(g, x, defs, sources, rows, left)?
            }
            Term::App(_, xs) => {
                for x in xs {
                    visit(g, x, defs, sources, rows, left)?;
                }
            }
            _ => return Ok(()),
        }
        let Term::App(f, x) = &*t else { return Ok(()) };
        let Term::SpecFn { module, name } = f.as_ref() else {
            return Ok(());
        };
        if rows.len() >= 512 || sources.iter().any(|s| **s == *t) {
            return Ok(());
        }
        let Some((params, _)) = defs.datatypes().signature(module, name) else {
            return Ok(());
        };
        for &source in sources {
            let Term::App(h, y) = source else { continue };
            if h != f || y.len() != x.len() || x.len() != params.len() {
                continue;
            }
            let mut different_list = 0;
            let mut compatible = true;
            for (k, (a, b)) in x.iter().zip(y).enumerate() {
                if a == b {
                    continue;
                }
                if matches!(&params[k], Carrier::List(_)) {
                    different_list += 1;
                    continue;
                }
                if defs
                    .fold_footprint(module, name)
                    .is_some_and(|fp| fp.shifted && (k == fp.start || k == fp.end))
                {
                    continue;
                }
                // The fixed observations interpreter may use a concrete param
                // of the first call. Require shared actuals up to congruence.
                if matches!((a, b), (Term::Int(_), Term::Int(_))) {
                    compatible = false;
                    break;
                }
                let mut q = g.clone();
                q.claim = eq(a.clone(), b.clone());
                if !congruence::establish(&q) {
                    compatible = false;
                    break;
                }
            }
            if compatible && different_list == 1 {
                if let Ok(extra) = same(g, defs, t, source) {
                    rows.extend(extra);
                    *t = source.clone();
                    break;
                }
            }
        }
        Ok(())
    }
    let mut rows = Vec::new();
    visit(g, target, defs, &sources, &mut rows, &mut 1024)?;
    Ok(rows)
}

#[cfg(test)]
mod shifted_tests {
    use super::*;
    use crate::native_proof::{kernel, search};
    use ukehi::term::{app, infix};
    use ukehi::{GoalBinder, Hyp};
    const SRC: &str = r#"
spec fn mix(v:int,b:int)->int{v+b}
spec fn fold(s:Seq<u8>,a:int,b:int)->int requires 0<=a<=b<=s.len() decreases b-a
{if b==a {0} else {mix(fold(s,a,b-1),s[b-1] as int)}}"#;
    #[test]
    fn shifted_fold_needs_every_corresponding_cell_and_a_position_independent_step() {
        let lhs = Bv::new("xs");
        let rhs = Bv::new("ys");
        let start = Bv::new("start");
        let j = Bv::new("j");
        let read = |s: &Bv, i| seq_get(s.var(), i);
        let add = |a, b| infix(Op::Add, int(a), b);
        for (actual_start, delta, change, good) in [
            (5, 0, false, true),
            (5, 1, false, false),
            (5, 0, true, false),
            (4, 0, false, false),
        ] {
            let src = if change {
                SRC.replace("s[b-1] as int", "s[b-1] as int + a")
            } else {
                SRC.into()
            };
            let p = makoto_front::check_package(
                &[
                    ("src/main.mkt", b"fn main() {}"),
                    ("src/main.spec.mkt", src.as_bytes()),
                ],
                &makoto_front::Options {
                    package: "folds".into(),
                    granted: None,
                },
            )
            .unwrap();
            let defs = DefinitionBodies::from_program(&p.program).unwrap();
            assert_eq!(
                defs.fold_footprint("main", "fold").unwrap().shifted,
                !change
            );
            let wf = |s: &Bv| {
                Term::Forall(
                    j.clone(),
                    Carrier::Int,
                    Box::new(imp(
                        le(int(0), j.var()),
                        imp(
                            lt(j.var(), seq_len(s.var())),
                            and(le(int(0), read(s, j.var())), le(read(s, j.var()), int(255))),
                        ),
                    )),
                )
            };
            let pair = eq(read(&lhs, add(5 + delta, j.var())), read(&rhs, j.var()));
            let agreement = Term::Forall(
                j.clone(),
                Carrier::Int,
                Box::new(imp(and(le(int(0), j.var()), lt(j.var(), int(2))), pair)),
            );
            let call = |x: &Bv, a, b| {
                app(
                    Term::SpecFn {
                        module: "main".into(),
                        name: "fold".into(),
                    },
                    vec![x.var(), a, b],
                )
            };
            let g = Goal {
                binders: [&lhs, &rhs]
                    .iter()
                    .map(|v| GoalBinder {
                        bv: (*v).clone(),
                        carrier: Carrier::List(Box::new(Carrier::Int)),
                        source: String::new(),
                    })
                    .chain(std::iter::once(GoalBinder {
                        bv: start.clone(),
                        carrier: Carrier::Int,
                        source: String::new(),
                    }))
                    .collect(),
                hyps: [
                    wf(&lhs),
                    wf(&rhs),
                    eq(start.var(), int(actual_start)),
                    le(int(7), seq_len(lhs.var())),
                    le(int(2), seq_len(rhs.var())),
                    agreement,
                ]
                .into_iter()
                .map(|term| Hyp {
                    term,
                    origin: String::new(),
                })
                .collect(),
                claim: eq(
                    call(&lhs, start.var(), add(5, int(2))),
                    call(&rhs, int(0), int(2)),
                ),
            };
            let r = matrices(&g, &defs);
            let ok = r.as_ref().is_ok_and(|(rs, _)| {
                rs.iter()
                    .all(|r| search::refute(r).is_some_and(|w| kernel::check(r, &w).unwrap()))
            });
            assert_eq!(ok, good, "{r:?}");
        }
    }
}
