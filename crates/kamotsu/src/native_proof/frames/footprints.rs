//! A point write preserves a pure call when it misses its finite observations.
//! A quantified element-domain test can change even outside those observations.
//! Require the old and new element to satisfy it, or use the existing original
//! whole-list range premise for the old element. Outside the list the write is
//! an identity and the same implication remains sufficient.
use super::{app, walk};
use ukehi::term::{and, conj, imp, infix, int, le, lt, seq_get, Carrier, Op, Term};
use ukehi::{DefinitionBodies, Hyp};

pub(super) fn add(
    t: &Term,
    defs: &DefinitionBodies,
    known: &[(Term, i128, i128)],
    facts: &mut Vec<Hyp>,
    attempts: &mut usize,
) {
    walk(
        t,
        |node| {
            if facts.len() >= 12 {
                return;
            }
            let Term::App(head, actuals) = node else {
                return;
            };
            let Term::SpecFn { module, name } = head.as_ref() else {
                return;
            };
            let Some((_, sort)) = defs.datatypes().signature(module, name) else {
                return;
            };
            for (pos, actual) in actuals.iter().enumerate() {
                let Some([list, index, value]) = app(actual, "Makoto.Seq.update") else {
                    continue;
                };
                if !walk(node, |_| {}, 96) {
                    continue;
                }
                let Some(remaining) = attempts.checked_sub(1) else {
                    return;
                };
                *attempts = remaining;
                let Some(fp) = defs.list_footprint(module, name, actuals, pos) else {
                    continue;
                };
                let mut guards = vec![];
                if let (Some(min), Some(max)) = (fp.indices.first(), fp.indices.last()) {
                    guards.push(infix(
                        Op::Or,
                        lt(index.clone(), int(*min)),
                        lt(int(*max), index.clone()),
                    ));
                }
                for &(lo, hi) in &fp.element_ranges {
                    let bound = |v: Term| and(le(int(lo), v.clone()), le(v, int(hi)));
                    if !known
                        .iter()
                        .any(|(s, a, b)| s == list && lo <= *a && *b <= hi)
                    {
                        guards.push(bound(seq_get(list.clone(), index.clone())));
                    }
                    // Integer reads return zero off-list. A whole positive
                    // range containing zero therefore bounds every read.
                    let typed_read = matches!(app(value,"Makoto.Seq.get"), Some([src,_])
                        if lo<=0 && 0<=hi && known.iter().any(|(s,a,b)|s==src && lo<=*a && *b<=hi));
                    if !typed_read {
                        guards.push(bound(value.clone()));
                    }
                }
                let mut original = actuals.clone();
                original[pos] = list.clone();
                let rel = infix(
                    if *sort == Carrier::Prop {
                        Op::Iff
                    } else {
                        Op::Eq
                    },
                    node.clone(),
                    Term::App(head.clone(), original),
                );
                let fact = imp(conj(guards), rel);
                if !facts.iter().any(|h| h.term == fact) {
                    facts.push(Hyp {
                        term: fact,
                        origin: "unchanged observed specification inputs".into(),
                    });
                }
                if facts.len() >= 12 {
                    return;
                }
            }
        },
        1024,
    );
}

#[cfg(test)]
mod tests {
    use super::*;
    use makoto_core::{IntTy, Ty};
    use makoto_validate::build::*;
    use ukehi::term::{app, eq, Bv};
    use ukehi::{Goal, GoalBinder};

    // A one-byte change can flip the off-domain default without touching a
    // byte the selected prefix reads. Both facts must be tracked.
    fn table() -> DefinitionBodies {
        let mut p = ProgramBuilder::new("f");
        let id = p.reserve_spec_fn();
        let mut f = SpecFnBuilder::new("f", "prefix", Ty::MathInt);
        let list = f.param("s", Ty::Seq(Box::new(Ty::Int(IntTy::U8))));
        let n = f.param("n", Ty::MathInt);
        let list = f.var(list);
        let n = f.var(n);
        f.requires(s_ge(n.clone(), s_int(0)));
        f.decreases(n.clone());
        let last = s_sub(n.clone(), s_int(1));
        let body = s_if(
            s_eq(n, s_int(0)),
            s_int(0),
            s_add(
                s_call(id, vec![list.clone(), last.clone()], Ty::MathInt),
                s_lift(s_index(list, last)),
            ),
        );
        p.define_spec_fn(id, f.finish(Some(id), body));
        DefinitionBodies::from_program(&p.finish()).unwrap()
    }
    #[test]
    fn observed_indices_and_entire_domain_come_from_the_regenerated_body() {
        let defs = table();
        let s = Bv::new("s");
        let n = Bv::new("s");
        let fp = defs
            .list_footprint("f", "prefix", &[s.var(), int(3)], 0)
            .unwrap();
        assert_eq!(fp.indices.into_iter().collect::<Vec<_>>(), [0, 1, 2]);
        assert_eq!(
            fp.element_ranges.into_iter().collect::<Vec<_>>(),
            [(0, 255)]
        );
        assert!(defs
            .list_footprint("f", "prefix", &[s.var(), n.var()], 0)
            .is_none());
        assert!(defs
            .list_footprint("f", "prefix", &[s.var(), int(1000)], 0)
            .is_none());
        assert!(defs
            .list_footprint("f", "prefix", &[s.var(), int(3)], 1)
            .is_none());
    }
    #[test]
    fn change_inside_prefix_or_outside_domain_can_change_value() {
        let defs = table();
        let s = Bv::new("s");
        let i = Bv::new("i");
        let q = Bv::new("i");
        let get = seq_get(s.var(), q.var());
        let wf = Term::Forall(
            q.clone(),
            Carrier::Int,
            Box::new(imp(
                le(int(0), q.var()),
                imp(
                    lt(q.var(), ukehi::term::seq_len(s.var())),
                    and(le(int(0), get.clone()), le(get, int(255))),
                ),
            )),
        );
        let sf = |l| {
            app(
                Term::SpecFn {
                    module: "f".into(),
                    name: "prefix".into(),
                },
                vec![l, int(1)],
            )
        };
        for (slot, change, valid) in [(1, 10, true), (0, 8, false), (1, 256, false)] {
            let set = app(
                Term::Const("Makoto.Seq.update"),
                vec![s.var(), i.var(), int(change)],
            );
            let g = Goal {
                binders: vec![
                    GoalBinder {
                        bv: s.clone(),
                        carrier: Carrier::List(Box::new(Carrier::Int)),
                        source: "s".into(),
                    },
                    GoalBinder {
                        bv: i.clone(),
                        carrier: Carrier::Int,
                        source: "i".into(),
                    },
                ],
                hyps: vec![wf.clone(), eq(sf(s.var()), int(7)), eq(i.var(), int(slot))]
                    .into_iter()
                    .map(|term| Hyp {
                        term,
                        origin: String::new(),
                    })
                    .collect(),
                claim: eq(sf(set), int(7)),
            };
            let (b, _) = super::super::matrices(&g, &defs).unwrap();
            let checked = b.iter().all(|r| {
                crate::native_proof::search::refute(r)
                    .is_some_and(|w| crate::native_proof::kernel::check(r, &w).unwrap())
            });
            assert_eq!(checked, valid, "slot={slot} change={change}");
        }
    }
}
