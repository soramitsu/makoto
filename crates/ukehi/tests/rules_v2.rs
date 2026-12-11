//! Rules version 2 on 0.1 programs (D-193, D-200, plan §4.1 S2-22): every 0.1 program gets
//! exactly its rules-version-1 obligations under rules version 2 — the same ids, classes,
//! goal statements, `Defs` and `Goals` text — and only the goal digests move, because the
//! rule version is a member of the digest record (A1 §9). Rules version 1 itself is
//! unchanged: its digests are the checked-in golden digests (`tests/golden.rs`).

mod common;

use makoto_core::Program;
use ukehi::*;

fn programs() -> Vec<(&'static str, Program)> {
    let mut v = makoto_validate::samples::all();
    v.extend([
        ("get_or_zero", common::get_or_zero()),
        ("assert_pair", common::assert_pair()),
        ("ledger_sum", common::ledger_sum()),
        ("used_recursive_let", common::used_recursive_let()),
        ("unused_recursive_let", common::unused_recursive_let()),
        ("wildcard_match_self_call", common::wildcard_match_self_call()),
        ("guarded_recursion", common::guarded_recursion()),
        ("cross_item_capture", common::cross_item_capture()),
        ("search_sorted", common::search_sorted()),
        ("keep_slice", common::keep_slice()),
        ("touch_slice", common::touch_slice()),
        ("binary_search_lo_mid", common::binary_search_lo_mid()),
        ("refined_write_through_mut", common::refined_write_through_mut()),
        ("exists_nat_minus_one", common::exists_nat_minus_one()),
        ("signed_division", common::signed_division(-3)),
    ]);
    v
}

#[test]
fn v1_programs_keep_their_goals_under_rules_version_2() {
    for (name, p) in programs() {
        same_goals(name, &p);
    }
}

/// Plan §4.2 (L6 gates): the 7 acceptance packages and Norito, from their golden 0.1 Core
/// (`makoto-core/tests/golden`, the bytes `makotoc emit-core` produces), keep their goals
/// under rules version 2 apart from the rule version in each goal digest.
#[test]
fn acceptance_packages_keep_their_goals_under_rules_version_2() {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../makoto-core/tests/golden");
    for name in ["search", "transfer", "fill", "mask", "codec", "divrem", "ledger", "norito"] {
        let bytes = std::fs::read(dir.join(format!("{name}.core.json"))).unwrap_or_else(|e| panic!("{name}: {e}"));
        let text = std::str::from_utf8(&bytes).unwrap().strip_suffix('\n').expect("emit-core ends its output with a newline");
        let p: Program = serde_json::from_str(text).unwrap_or_else(|e| panic!("{name}: {e}"));
        same_goals(name, &p);
    }
}

fn same_goals(name: &str, p: &Program) {
    let o1 = enumerate(p).unwrap_or_else(|d| panic!("{name}: {d:#?}"));
    let o2 = enumerate_with(p, Rules::V2).unwrap_or_else(|d| panic!("{name} (rules 2): {d:#?}"));
    assert_eq!(o1.rules, Rules::V1);
    assert_eq!(o2.rules, Rules::V2);
    // Binder ids come from a process-wide counter; the printed statements below compare
    // the goals themselves.
    let shape = |o: &Obligations| {
        o.list.iter().map(|x| (x.id.clone(), x.class, x.item.clone(), x.site, x.description.clone(), x.depends_on.clone())).collect::<Vec<_>>()
    };
    assert_eq!(shape(&o1), shape(&o2), "{name}: obligations differ between rule versions");
    assert_eq!(o1.ledger, o2.ledger, "{name}: ledgers differ between rule versions");
    let b1 = emit(p, &o1).unwrap_or_else(|d| panic!("{name}: {d:#?}"));
    let b2 = emit(p, &o2).unwrap_or_else(|d| panic!("{name} (rules 2): {d:#?}"));
    assert_eq!(b1.defs, b2.defs, "{name}: Defs differ");
    assert_eq!(b1.goals, b2.goals, "{name}: Goals differ");
    assert_eq!(b1.prelude_digest, b2.prelude_digest);
    assert_eq!(b1.definitions_digest, b2.definitions_digest);
    assert_eq!(b2.rules, Rules::V2);
    assert_eq!(b1.goal_names.len(), b2.goal_names.len());
    for (g1, g2) in b1.goal_names.iter().zip(&b2.goal_names) {
        assert_eq!(g1.id, g2.id);
        assert_eq!(g1.statement, g2.statement, "{name}: {} statement differs", g1.id);
        assert_eq!(g1.digest, goal_digest(&b1.prelude_digest, &b1.definitions_digest, &g1.statement));
        assert_eq!(g1.digest, goal_digest_with(Rules::V1, &b1.prelude_digest, &b1.definitions_digest, &g1.statement));
        assert_eq!(g2.digest, goal_digest_with(Rules::V2, &b2.prelude_digest, &b2.definitions_digest, &g2.statement));
        assert_ne!(g1.digest, g2.digest, "{name}: {} digest does not record the rule version", g1.id);
    }
}

#[test]
fn rule_version_numbers() {
    assert_eq!(Rules::default(), Rules::V1);
    assert_eq!(Rules::V1.number(), RULE_VERSION);
    assert_eq!(Rules::V2.number(), RULE_VERSION_2);
    assert_eq!((RULE_VERSION, RULE_VERSION_2), (1, 2));
}
