//! Check the exact constructor equation against a regenerated linked fold.
use super::*;
use ukehi::term::{Carrier, Term};

const SOURCE: &str = include_str!("../../../tests/fixtures/linked_map.mkt");

fn step(source: &str) -> (Generated, DefinitionBodies, usize) {
    let (g, definitions) = linear4::generate_02(&format!("{source}\nfn main() {{}}"));
    let i = g
        .obligations
        .list
        .iter()
        .position(|o| o.id == "main::step#d.lemma.1")
        .unwrap();
    (g, definitions, i)
}

#[test]
fn step_replays_only_with_both_actual_guards() {
    let (mut g, defs, i) = step(SOURCE);
    let original = g.obligations.list[i].goal.clone();
    assert!(defs.fold_step(&original));
    let key = base(&g, &Digest([7; 32]));
    let Outcome::Accepted { evidence, .. } = produce(&defs, &g, key, i) else {
        panic!("missing linked step evidence")
    };
    let decode = || serde_json::from_slice::<Certificate>(&evidence).unwrap();
    let cert = decode();
    assert_eq!(cert.profile, FOLD_STEP);
    assert!(cert.prepared);
    assert!(matches!(
        replay(&defs, &g, key, i, &evidence),
        Outcome::Accepted { .. }
    ));
    let mut wrong = decode();
    wrong.prepared = false;
    rejected(&g, &defs, i, &wrong);
    let mut wrong = decode();
    wrong.profile = MAP_CANCEL.into();
    rejected(&g, &defs, i, &wrong);
    let mut wrong = decode();
    wrong.weights.push(vec![1]);
    rejected(&g, &defs, i, &wrong);
    let mut wrong = decode();
    wrong.weights.iter_mut().for_each(|w| w.fill(0));
    rejected(&g, &defs, i, &wrong);

    assert_eq!(original.hyps.len(), 2);
    for j in 0..2 {
        let mut changed = original.clone();
        changed.hyps[j].term = Term::True;
        g.obligations.list[i].goal = changed;
        rejected(&g, &defs, i, &cert);
    }
    let mut changed = original.clone();
    changed.binders[1].bv.id = changed.binders[0].bv.id;
    assert!(!defs.fold_step(&changed));
    let mut changed = original.clone();
    changed.binders[1].carrier = Carrier::Int;
    assert!(!defs.fold_step(&changed));
    let mut changed = original;
    changed.hyps.swap(0, 1);
    assert!(!defs.fold_step(&changed));
}

#[test]
fn changing_the_call_or_the_fold_invalidates_the_step() {
    let (g, defs, i) = step(SOURCE);
    let key = base(&g, &Digest([7; 32]));
    let Outcome::Accepted { evidence, .. } = produce(&defs, &g, key, i) else {
        panic!("missing evidence")
    };
    let (decl, theorem) = SOURCE.split_once("lemma step").unwrap();
    for source in [
        format!("{decl}lemma step{}", theorem.replace("n.key", "n.other")),
        format!("{decl}lemma step{}", theorem.replace("n.rest", "None")),
        format!(
            "{decl}lemma step{}",
            theorem.replace("apply(m, n.key, n.prev)", "m")
        ),
        format!("{decl}lemma step{}", theorem.replace("Some(n)", "None")),
        format!("{}lemma step{theorem}", decl.replace("n.key", "n.other")),
    ] {
        let (changed, defs, j) = step(&source);
        assert!(!defs.fold_step(&changed.obligations.list[j].goal));
        // Even a witness with matching new identifiers must fail the rule itself.
        let mut cert: Certificate = serde_json::from_slice(&evidence).unwrap();
        cert.base = base(&changed, &Digest([8; 32]));
        cert.goal = changed.bundle.goal_names[j].digest;
        rejected(&changed, &defs, j, &cert);
        assert!(matches!(
            produce(&defs, &changed, cert.base, j),
            Outcome::Open { .. }
        ));
    }
}
