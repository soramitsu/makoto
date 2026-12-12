//! Check inverse updates from real source, including changed goals and evidence.
use super::super::linear4::prepare_map_cancel;
use super::linear4::generate_02;
use super::*;

const SAVED: &str = r#"
spec fn restore(m: Map<Seq<u8>, Seq<u8>>, k: Seq<u8>, prev: Option<Vec<u8>>) -> Map<Seq<u8>, Seq<u8>> {
    match prev { Some(v) => m.insert(k, v@), None => m.remove(k), }
}

lemma test(m: Map<Seq<u8>, Seq<u8>>, k: Seq<u8>, v: Seq<u8>, prev: Option<Vec<u8>>)
    requires match prev { Some(x) => m.get(k) == Some(x@), None => !m.contains_key(k), }
    ensures restore(m.insert(k, v), k, prev) == m
{}
fn main() {}
"#;

const DIRECT: &str = r#"
lemma test(m: Map<int, int>, other: Map<int, int>, k: int, q: int, v: int, saved: int)
    requires m.get(k) == Some(saved)
    ensures m.insert(k, v).insert(k, saved) == m
{}
fn main() {}
"#;

fn target(source: &str) -> (Generated, DefinitionBodies, usize) {
    let (g, defs) = generate_02(source);
    let i = g
        .obligations
        .list
        .iter()
        .position(|o| o.id == "main::test#d.lemma.1")
        .unwrap();
    (g, defs, i)
}

fn accepted(source: &str) -> Certificate {
    let (g, defs, i) = target(source);
    let base = base(&g, &Digest([7; 32]));
    let result = produce(&defs, &g, base, i);
    let Outcome::Accepted { evidence, .. } = result else {
        panic!("{source}\n{result:?}")
    };
    let decode = || serde_json::from_slice::<Certificate>(&evidence).unwrap();
    let cert = decode();
    assert_eq!(cert.profile, MAP_CANCEL);
    assert!(cert.prepared);
    assert!(matches!(
        replay(&defs, &g, base, i, &evidence),
        Outcome::Accepted { .. }
    ));
    let mut bad = decode();
    bad.weights.push(vec![1]);
    rejected(&g, &defs, i, &bad);
    let mut bad = decode();
    bad.weights.iter_mut().for_each(|w| w.fill(0));
    rejected(&g, &defs, i, &bad);
    let mut bad = decode();
    bad.prepared = false;
    rejected(&g, &defs, i, &bad);
    let mut bad = decode();
    bad.profile = FOLD_STEP.into();
    rejected(&g, &defs, i, &bad);
    cert
}

/// Rebind the receipt to the changed program. Rejection has to come
/// from checking the new statement and definitions, not stale digests.
fn false_goal(source: &str, cert: &Certificate) {
    let (g, defs, i) = target(source);
    let mut changed: Certificate = serde_json::from_slice(&cert.encode().unwrap()).unwrap();
    changed.base = base(&g, &Digest([7; 32]));
    changed.goal = g.bundle.goal_names[i].digest;
    assert_eq!(changed.id, g.obligations.list[i].id);
    assert!(
        prepare_map_cancel(&g.obligations.list[i].goal, &defs).is_err(),
        "{source}"
    );
    rejected(&g, &defs, i, &changed);
    assert!(
        matches!(produce(&defs, &g, changed.base, i), Outcome::Open { .. }),
        "{source}"
    );
}

#[test]
fn both_writes_restore_a_present_or_absent_key() {
    for first in ["m.insert(k, v)", "m.remove(k)"] {
        let present = DIRECT.replace("m.insert(k, v)", first);
        accepted(&present);
        for premise in ["!m.contains_key(k)", "m.get(k) == None"] {
            let missing = present
                .replace("m.get(k) == Some(saved)", premise)
                .replace(".insert(k, saved)", ".remove(k)");
            accepted(&missing);
        }
    }
    let absent = DIRECT
        .replace("m.get(k) == Some(saved)", "!m.contains_key(k)")
        .replace(".insert(k, saved)", ".remove(k)");
    let cert = accepted(&absent);
    for changed in [
        absent.replace("!m.contains_key(k)", "m.contains_key(k)"),
        absent.replace("!m.contains_key(k)", "!m.contains_key(q)"),
        absent.replace("!m.contains_key(k)", "m.get(k) == Some(saved)"),
        absent.replace(".remove(k)", ".remove(q)"),
    ] {
        false_goal(&changed, &cert);
    }
}

#[test]
fn every_occurrence_of_the_map_key_and_saved_value_matters() {
    let cert = accepted(DIRECT);
    for changed in [
        DIRECT.replace("m.insert", "other.insert"),
        DIRECT.replace("m.get", "other.get"),
        DIRECT.replace("== m\n", "== other\n"),
        DIRECT.replace("get(k)", "get(q)"),
        DIRECT.replace("insert(k, v)", "insert(q, v)"),
        DIRECT.replace("insert(k, saved)", "insert(q, saved)"),
        DIRECT.replace("insert(k, saved)", "insert(k, v)"),
        DIRECT.replace("Some(saved)", "Some(v)"),
        DIRECT.replace("requires m.get", "requires k == q ==> m.get"),
        DIRECT.replace("requires m.get", "requires k == q || m.get"),
        DIRECT.replace("requires m.get(k) == Some(saved)", ""),
    ] {
        false_goal(&changed, &cert);
    }
}

#[test]
fn match_on_the_same_option_rechecks_the_admitted_body() {
    let cert = accepted(SAVED);
    accepted(&SAVED.replace("m.insert(k, v)", "m.remove(k)"));
    accepted(&SAVED.replace("restore", "renamed"));
    for changed in [
        SAVED.replace("Some(x@)", "Some(v)"),
        SAVED.replace("!m.contains_key(k)", "true"),
        SAVED.replace("m.get(k) == Some(x@)", "true"),
        SAVED.replace("m.insert(k, v@)", "m.insert(k, k)"),
        SAVED.replace("m.remove(k)", "m"),
        SAVED.replace("m.insert(k, v)", "m.insert(v, v)"),
        SAVED.replace("), k, prev)", "), v, prev)"),
        SAVED.replace("requires match prev", "requires k == v ==> match prev"),
        SAVED
            .replace("v: Seq<u8>, prev:", "v: Seq<u8>, p: Option<Vec<u8>>, prev:")
            .replace("requires match prev", "requires match p"),
    ] {
        false_goal(&changed, &cert);
    }
}

#[test]
fn unsupported_scopes_and_exhausted_bounds_are_refused() {
    use ukehi::term::{Carrier, Pat, Term};
    let (g, defs, i) = target(SAVED);
    let goal = &g.obligations.list[i].goal;
    let mut changed = goal.clone();
    changed.binders[1].carrier = Carrier::Bool;
    assert!(prepare_map_cancel(&changed, &defs).is_err());
    let mut changed = goal.clone();
    changed.binders.push(changed.binders[0].clone());
    assert!(prepare_map_cancel(&changed, &defs).is_err());
    let mut changed = goal.clone();
    let Term::Match(_, arms) = &mut changed.hyps.last_mut().unwrap().term else {
        panic!()
    };
    let Pat::Some(Some(x)) = &mut arms[0].0 else {
        panic!()
    };
    x.id = changed.binders[0].bv.id;
    assert!(prepare_map_cancel(&changed, &defs).is_err());
    let mut changed = goal.clone();
    changed
        .hyps
        .resize(97, changed.hyps.last().unwrap().clone());
    assert!(prepare_map_cancel(&changed, &defs).is_err());
}
