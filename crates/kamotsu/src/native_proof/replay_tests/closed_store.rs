//! Exercise the production linked source, including the guards of every
//! specification declaration reached by the closed evaluator.
use super::*;
use crate::native_proof::linear4::prepare_closed_store;
use ukehi::term::{and, app, app1, eq, imp, int, le, lt, not, Bv, Carrier, Term};
use ukehi::Goal;

#[test]
fn closed_store_replays_the_checked_store_and_rejects_changed_claims() {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/0.2/kvstore");
    let package = crate::load(&path).unwrap();
    let (mut g, defs) = super::linear4::generated(package.program(), package.rules());
    let key = base(&g, &Digest([7; 32]));
    let indices: Vec<_> = g
        .obligations
        .list
        .iter()
        .enumerate()
        .filter(|(_, o)| o.class == Class::Example && o.item.starts_with("kvstore::@example"))
        .map(|(i, _)| i)
        .collect();
    assert_eq!(indices.len(), 40);
    let mut utf8_checks = 0;
    for i in indices {
        let ob = &g.obligations.list[i];
        // The six UTF-8 preconditions contain only byte literals. Run normal
        // proof selection for them and force the store rule on the other 34.
        if matches!(&ob.goal.claim, Term::App(head, _)
            if matches!(head.as_ref(), Term::SpecFn { module, name }
                if module == "string" && name == "utf8"))
        {
            let result = produce(&defs, &g, key, i);
            let Outcome::Accepted { evidence, .. } = result else {
                panic!("{}: {result:?}", ob.id)
            };
            assert!(matches!(
                replay(&defs, &g, key, i, &evidence),
                Outcome::Accepted { .. }
            ));
            utf8_checks += 1;
            continue;
        }
        let prepared =
            prepare_closed_store(&ob.goal, &defs).unwrap_or_else(|why| panic!("{}: {why}", ob.id));
        assert_eq!(prepared.claim, Term::True, "{}", ob.id);
        let result = search_goal(&defs, &g, key, i, &prepared, Some(CLOSED_STORE), &mut 0);
        let Outcome::Accepted { evidence, .. } = result else {
            panic!("{}: {result:?}", ob.id)
        };
        let mut cert: Certificate = serde_json::from_slice(&evidence).unwrap();
        assert_eq!(cert.profile, CLOSED_STORE);
        assert!(cert.prepared);
        assert!(matches!(
            replay(&defs, &g, key, i, &evidence),
            Outcome::Accepted { .. }
        ));
        // Keep the binding fixed so only checker replay can reject this change.
        let claim = ob.goal.claim.clone();
        g.obligations.list[i].goal.claim = not(claim.clone());
        rejected(&g, &defs, i, &cert);
        g.obligations.list[i].goal.claim = claim;
        cert.prepared = false;
        rejected(&g, &defs, i, &cert);
        cert.prepared = true;
        if cert.weights.pop().is_none() {
            cert.weights.push(vec![1]);
        }
        rejected(&g, &defs, i, &cert);
    }
    assert_eq!(utf8_checks, 6);
}

#[test]
fn closed_store_checks_the_recursive_domain_before_evaluating_the_body() {
    let (_, defs) = super::linear4::generate_02(
        r#"
spec fn skip(m: Map<int, int>, n: int) -> Map<int, int>
    requires 0 <= n
    decreases n
{
    if n > 0 { skip(m, n - 1) } else { m }
}

fn main() {
    let i: u8 = 1;
    assert i == 1;
}
"#,
    );
    let empty = app(
        Term::Const("@Makoto.V2.Map.empty"),
        vec![Term::Type(Carrier::Int), Term::Type(Carrier::Int)],
    );
    let full = app(
        Term::Const("Makoto.V2.Map.insert"),
        vec![empty.clone(), int(0), int(1)],
    );
    // The body alone returns the nonempty map even at -1. Only the
    // declaration guard selects the emitted empty default there.
    let check = |n: i32, expected: &Term| {
        let call = app(
            Term::SpecFn {
                module: "main".into(),
                name: "skip".into(),
            },
            vec![full.clone(), int(n)],
        );
        let goal = Goal {
            binders: vec![],
            hyps: vec![],
            claim: eq(call, expected.clone()),
        };
        prepare_closed_store(&goal, &defs).unwrap().claim
    };
    assert_eq!(check(1, &full), Term::True);
    assert_eq!(check(0, &empty), Term::False);
    assert_eq!(check(-1, &empty), Term::True);
    assert_eq!(check(-1, &full), Term::False);
}

#[test]
fn closed_store_uses_extensional_support_and_checked_carriers() {
    let defs = DefinitionBodies::default();
    let check = |claim| {
        prepare_closed_store(
            &Goal {
                binders: vec![],
                hyps: vec![],
                claim,
            },
            &defs,
        )
        .map(|g| g.claim)
    };
    let map = || {
        app(
            Term::Const("@Makoto.V2.Map.empty"),
            vec![Term::Type(Carrier::Int), Term::Type(Carrier::Int)],
        )
    };
    let add = |m, k, v| app(Term::Const("Makoto.V2.Map.insert"), vec![m, k, v]);
    let a = add(add(map(), int(0), int(1)), int(1), int(2));
    let b = add(
        add(add(map(), int(1), int(3)), int(1), int(2)),
        int(0),
        int(1),
    );
    assert_eq!(check(eq(a.clone(), b)), Ok(Term::True));
    assert_eq!(
        check(eq(a.clone(), add(a.clone(), int(1), int(7)))),
        Ok(Term::False)
    );
    let domain = app1("Makoto.V2.Map.dom", a.clone());
    assert_eq!(
        check(eq(app1("Makoto.V2.Set.len", domain.clone()), int(2))),
        Ok(Term::True)
    );
    let drop_one = app(
        Term::Const("Makoto.V2.Set.remove"),
        vec![domain.clone(), int(1)],
    );
    let restore = app(Term::Const("Makoto.V2.Set.insert"), vec![drop_one, int(1)]);
    assert_eq!(check(eq(domain, restore)), Ok(Term::True));
    let k = Bv::new("k");
    let v = Bv::new("v");
    let each = |key, pred| {
        let get = app(Term::Const("Makoto.V2.Map.get"), vec![a.clone(), key]);
        let body = imp(eq(get, app1("some", v.var())), pred);
        let inner = Term::Forall(v.clone(), Carrier::Int, Box::new(body));
        Term::Forall(k.clone(), Carrier::Int, Box::new(inner))
    };
    assert_eq!(check(each(k.var(), lt(k.var(), v.var()))), Ok(Term::True));
    assert_eq!(check(each(k.var(), eq(v.var(), int(1)))), Ok(Term::False));
    assert!(check(each(int(0), eq(v.var(), int(1)))).is_err());
    let range = |lo, hi| {
        let guard = and(le(lo, k.var()), lt(k.var(), hi));
        let pred = eq(
            app1("Makoto.V2.Map.dom", a.clone()),
            app1("Makoto.V2.Map.dom", a.clone()),
        );
        Term::Forall(k.clone(), Carrier::Int, Box::new(imp(guard, pred)))
    };
    assert_eq!(check(range(int(0), int(3))), Ok(Term::True));
    assert!(check(range(k.var(), int(3))).is_err());
    assert!(check(range(int(0), int(129))).is_err());
    assert!(check(eq(a.clone(), add(a.clone(), Term::BTrue, int(1)))).is_err());
    assert!(check(eq(a.clone(), add(a.clone(), int(1), Term::BTrue))).is_err());
    assert!(check(eq(
        a.clone(),
        add(a.clone(), int(1), Bv::new("unknown").var())
    ))
    .is_err());
    let mut huge = map();
    for i in 0..129 {
        huge = add(huge, int(i), int(0));
    }
    assert!(check(eq(a, huge)).is_err());
}
