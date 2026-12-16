use super::*;
use ukehi::term::{not, Carrier, Term};

const FOLD: &str = r#"
spec fn remember(m: Map<int, Seq<u8>>, slot: int, bytes: Option<Vec<u8>>) -> Map<int, Seq<u8>> {
    match bytes {
        Some(v) => m.insert(slot, v@),
        None => m.remove(slot),
    }
}

spec fn fill(m: Map<int, Seq<u8>>, n: int, bytes: Option<Vec<u8>>) -> Map<int, Seq<u8>>
    decreases n
{
    if n > 0 { fill(remember(m, n, bytes), n - 1, bytes) } else { m }
}

fn main() {
    let n: u8 = 1;
    assert n == 1;
}
"#;

#[test]
fn structural_wf_rechecks_the_original_binders_premises_and_conclusion() {
    let (mut g, defs) = linear4::generate_02(FOLD);
    let key = base(&g, &Digest([7; 32]));
    let mut checked = 0;
    for i in 0..g.obligations.list.len() {
        if g.obligations.list[i].class != Class::Refinement {
            continue;
        }
        let original = g.obligations.list[i].goal.clone();
        assert!(defs.structural_result(&original));
        let prepared = super::super::linear4::prepare_structural_wf(&original, &defs).unwrap();
        let Outcome::Accepted { evidence, .. } =
            search_goal(&defs, &g, key, i, &prepared, Some(STRUCTURAL_WF), &mut 0)
        else {
            panic!("no witness for {}", g.obligations.list[i].id)
        };
        let mut cert: Certificate = serde_json::from_slice(&evidence).unwrap();
        assert!(matches!(
            replay(&defs, &g, key, i, &evidence),
            Outcome::Accepted { .. }
        ));
        cert.prepared = false;
        rejected(&g, &defs, i, &cert);
        cert.prepared = true;
        cert.weights.push(vec![1]);
        rejected(&g, &defs, i, &cert);
        cert.weights.pop();
        for k in 0..original.hyps.len() {
            let mut changed = original.clone();
            changed.hyps[k].term = Term::True;
            g.obligations.list[i].goal = changed;
            rejected(&g, &defs, i, &cert);
        }
        let mut changed = original.clone();
        changed.binders[0].carrier = Carrier::Bool;
        assert!(!defs.structural_result(&changed));
        let mut changed = original.clone();
        changed.binders[0].bv.id = changed.binders[1].bv.id;
        assert!(!defs.structural_result(&changed));
        let mut changed = original.clone();
        changed.claim = not(changed.claim);
        g.obligations.list[i].goal = changed;
        rejected(&g, &defs, i, &cert);
        g.obligations.list[i].goal = original;
        checked += 1;
    }
    assert_eq!(checked, 2);
}

#[test]
fn structural_wf_does_not_prove_application_semantics() {
    let (g, defs) = linear4::generate_02(&FOLD.replace("assert n == 1;", "assert n == 2;"));
    let i = g
        .obligations
        .list
        .iter()
        .position(|o| o.class == Class::Assert)
        .unwrap();
    assert!(!defs.structural_result(&g.obligations.list[i].goal));
    assert!(matches!(
        produce(&defs, &g, base(&g, &Digest([7; 32])), i),
        Outcome::Open { .. }
    ));
}
