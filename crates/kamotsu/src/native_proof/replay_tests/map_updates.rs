//! Rebind real accepted receipts to changed premises and claims. The verifier
//! must recompute both sides of the update equation before checking weights.
use super::super::linear4::prepare_map_updates;
use super::linear4::generate_02;
use super::*;

fn test_law(premise: &str, equation: &str, controls: &[(&str, &str)]) {
    let program = |p: &str, e: &str| {
        generate_02(&format!(
            "lemma test(m: Map<int, int>, n: Map<int, int>, k: int, q: int, r: int, v: int, w: int)
             requires {p} ensures {e} {{}} fn main() {{}}"
        ))
    };
    let (g, defs) = program(premise, equation);
    let i = g
        .obligations
        .list
        .iter()
        .position(|o| o.id == "main::test#d.lemma.1")
        .unwrap();
    let root = base(&g, &Digest([7; 32]));
    let Outcome::Accepted { evidence, .. } = produce(&defs, &g, root, i) else {
        panic!("{premise} / {equation}");
    };
    let decode = || serde_json::from_slice::<Certificate>(&evidence).unwrap();
    assert_eq!(decode().profile, MAP_UPDATES);
    assert!(matches!(
        replay(&defs, &g, root, i, &evidence),
        Outcome::Accepted { .. }
    ));
    let mut bad = decode();
    bad.weights.push(vec![1]);
    rejected(&g, &defs, i, &bad);
    let mut bad = decode();
    bad.weights.iter_mut().for_each(|row| row.fill(0));
    rejected(&g, &defs, i, &bad);
    let mut bad = decode();
    bad.prepared = false;
    rejected(&g, &defs, i, &bad);
    let mut bad = decode();
    bad.profile = MAP_CANCEL.into();
    rejected(&g, &defs, i, &bad);
    for (p, e) in controls {
        let (g, defs) = program(p, e);
        let mut bad = decode();
        assert_eq!(bad.id, g.obligations.list[i].id);
        bad.base = base(&g, &Digest([7; 32]));
        bad.goal = g.bundle.goal_names[i].digest;
        assert!(
            prepare_map_updates(&g.obligations.list[i].goal, &defs).is_err(),
            "{p} / {e}"
        );
        rejected(&g, &defs, i, &bad);
        assert!(
            matches!(produce(&defs, &g, bad.base, i), Outcome::Open { .. }),
            "{p} / {e}"
        );
    }
}

#[test]
fn commuting_updates_need_the_two_actual_keys_and_both_values() {
    let law = "m.insert(k,v).insert(q,w) == m.insert(q,w).insert(k,v)";
    test_law(
        "k != q",
        law,
        &[
            ("true", law),
            ("k == q", law),
            ("k != r", law),
            ("q != r ==> k != q", law),
            ("k != q || v == 0", law),
            (
                "k != q",
                "m.insert(k,v).insert(q,w) == n.insert(q,w).insert(k,v)",
            ),
            (
                "k != q",
                "m.insert(k,v).insert(q,w) == m.insert(q,v).insert(k,w)",
            ),
            (
                "k != q",
                "m.insert(k,v).insert(q,w) == m.insert(r,w).insert(k,v)",
            ),
            (
                "k != q",
                "m.insert(k,v).insert(q,w) == m.remove(q).insert(k,v)",
            ),
        ],
    );
    test_law(
        "q != k",
        "m.remove(k).insert(q,w) == m.insert(q,w).remove(k)",
        &[],
    );
    test_law(
        "k != q",
        "m.remove(k).remove(q) == m.remove(q).remove(k)",
        &[],
    );
}

#[test]
fn shadowing_preserves_only_the_outer_write_at_the_same_key() {
    test_law(
        "true",
        "m.insert(k,v).insert(k,w) == m.insert(k,w)",
        &[
            ("true", "m.insert(k,v).insert(k,w) == m.insert(k,v)"),
            ("true", "m.insert(q,v).insert(k,w) == m.insert(k,w)"),
            ("true", "m.insert(k,v).insert(k,w) == n.insert(k,w)"),
        ],
    );
    test_law("true", "m.remove(k) == m.insert(k,w).remove(k)", &[]);
    test_law("true", "m.remove(k).insert(k,w) == m.insert(k,w)", &[]);
    test_law("true", "m.remove(k).remove(k) == m.remove(k)", &[]);
}

#[test]
fn removing_an_absent_key_preserves_the_same_map() {
    let law = "m.remove(k) == m";
    test_law(
        "!m.contains_key(k)",
        law,
        &[
            ("m.contains_key(k)", law),
            ("!m.contains_key(q)", law),
            ("!n.contains_key(k)", law),
            ("v == 1 ==> !m.contains_key(k)", law),
            ("!m.contains_key(k)", "m.remove(k) == n"),
            ("!m.contains_key(k)", "m.insert(k, v) == m"),
        ],
    );
}
