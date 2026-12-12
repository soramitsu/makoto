use super::*;
use crate::{check_linked_package_as, source_map, LanguageProfile, Options};
use makoto_validate::build::*;

#[test]
fn each_invariant_clause_owns_its_binders_and_uses_its_own_receiver() {
    let files = [(
        "src/main.mkt",
        b"
        enum Mark { Pair(u8, u8, u8), Empty }
        struct Bag { mark: Mark, amount: u8 }
            invariant |x| match x.mark {
                Mark::Pair(a, _, c) =>
                    Map::empty::<u8, u8>().insert(a, x.amount).remove(c).get(a) == Some(x.amount)
                    && Set::empty::<u8>().insert(a).remove(c).contains(x.amount)
                    && Map::empty::<u8, u8>().insert(a, x.amount).dom().len() == 1
                    && Mark::Pair(x.amount, a, c) == x.mark,
                Mark::Empty => x.amount == 0,
            }
        fn carry(first: &mut Bag, second: Bag) -> Bag { second }
        fn main() {}
    "
        .as_slice(),
    )];
    let p = check_linked_package_as(LanguageProfile::V0_2, &files, &Options::default(), &[])
        .unwrap_or_else(|ds| panic!("{}", ds.render(&source_map(&files))))
        .program;
    makoto_validate::validate(&p).unwrap();
    let f = p.fns.iter().find(|f| f.name.name == "carry").unwrap();
    assert_eq!((f.requires.len(), f.ensures.len()), (2, 2));
    let mut declared = BTreeSet::new();
    for (clause, expected) in f
        .requires
        .iter()
        .chain(&f.ensures)
        .zip([Some(0), Some(1), None, Some(0)])
    {
        let mut payload = BTreeSet::new();
        let mut refs = BTreeSet::new();
        let mut receivers = Vec::new();
        visit_spec(&clause.prop, &mut |e| match &e.kind {
            SpecKind::SelfValue => panic!("predicate receiver survived expansion"),
            SpecKind::Local(id) => receivers.push(Some(id.0)),
            SpecKind::Result => receivers.push(None),
            SpecKind::Bound(id) => {
                refs.insert(*id);
            }
            SpecKind::Match(_, arms) => {
                for arm in arms {
                    if let SpecPattern::Bind { binders, .. } = &arm.pattern {
                        for b in binders.iter().flatten() {
                            assert!(declared.insert(b.id), "binder reused across clauses: {b:?}");
                            payload.insert(b.id);
                        }
                    }
                }
            }
            _ => {}
        });
        assert_eq!(payload.len(), 2);
        assert!(payload.is_subset(&refs));
        assert!(!receivers.is_empty() && receivers.iter().all(|id| *id == expected));
    }
}

#[test]
fn dependent_ranges_and_shadowed_patterns_never_capture_the_replacement() {
    // Repeated names intentionally hide all distinctions except binder identity.
    fn predicate(first: u32, value: Spec) -> Spec {
        let binder = |n| Binder {
            id: BoundId(first + n),
            name: "x".into(),
            ty: Ty::MathInt,
            range: None,
        };
        let mut i = binder(0);
        i.range = Some(Box::new((s_int(0), value.clone())));
        let mut j = binder(1);
        j.range = Some(Box::new((s_bound(&i), value.clone())));
        let (mut k, x, y) = (binder(2), binder(3), binder(4));
        k.range = Some(Box::new((s_bound(&i), s_bound(&j))));
        let payload = s_some(s_bound(&x));
        let tag = Spec::new(SpecKind::Tag(Box::new(payload)), Ty::MathInt, Span::DUMMY);
        let byte = s_machine(MachineOp::Cast, IntTy::U8, vec![value.clone()]);
        let bytes = Spec::new(
            SpecKind::SeqLit(vec![byte]),
            Ty::Vec(Box::new(Ty::Int(IntTy::U8))),
            Span::DUMMY,
        );
        let capacity = Spec::new(SpecKind::Capacity(Box::new(bytes)), Ty::MathInt, Span::DUMMY);
        let call = s_call(
            SpecFnId(0),
            vec![s_bound(&i), s_bound(&j), s_bound(&k), tag, s_bound(&y), value, capacity],
            Ty::Bool,
        );
        let branch = s_let(y, s_bound(&x), call);
        let body = s_match(
            s_some(s_bound(&k)),
            vec![
                (SpecPattern::Some(Some(x)), branch),
                (SpecPattern::None, s_eq(s_bound(&i), s_bound(&j))),
            ],
        );
        s_forall(vec![i, j], s_exists(vec![k], body))
    }

    let mut diagnostics = makoto_base::Diagnostics::new();
    let files = [("src/main.mkt", b"fn main() {}".as_slice())];
    let loaded = crate::load::load(&files, &[], LanguageProfile::V0_2, &mut diagnostics).unwrap();
    let mut env = Env::new(&loaded, LanguageProfile::V0_2);
    let cx = Ctx {
        module: 0,
        role: FileRole::Impl,
        imp: None,
        instance: None,
        record: None,
    };
    let mut item = ItemCx::new(&mut env, cx, Kind::SpecFn);
    let replacement = s_bound(&item.binder("x", Ty::MathInt));
    let source = predicate(0, s_self(Ty::MathInt));
    let mut scope = BTreeMap::from([(BoundId(0), BoundId(0))]);
    for first in [1, 6] {
        let copy = instantiate(&mut item, &source, &replacement, &mut scope);
        assert_eq!(copy, predicate(first, replacement.clone()));
        assert_eq!(scope, BTreeMap::from([(BoundId(0), BoundId(0))]));
    }
}
