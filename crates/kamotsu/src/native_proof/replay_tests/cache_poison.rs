//! A stale or malformed object must stay harmless even when deliberately installed
//! at the correct lookup key. Only the producer can rebind a candidate.
use super::*;
use crate::witness_cache::{self, CacheStatus, Keys};

const SOURCE: &str = r#"
spec fn add_one(x: int) -> int { x + 1 }
spec fn outer(x: int) -> int { add_one(x) }
spec fn unrelated() -> int { 4 }
fn check_value(x: u8) {
    assert outer(x as int) == (x as int) + 1;
}
fn main() {}
"#;

const TOOL: Digest = Digest([9; 32]);

fn assertion(source: &str) -> (Generated, DefinitionBodies, usize, Digest) {
    let (g, defs) = linear4::generate_02(source);
    let i = g
        .obligations
        .list
        .iter()
        .position(|o| o.class == Class::Assert)
        .unwrap();
    let key = Keys::new(TOOL, &g).for_goal(i);
    (g, defs, i, key)
}

#[test]
fn cross_package_rebinding_is_producer_only_and_requires_the_entire_proof() {
    let (g, defs, i, key) = assertion(SOURCE);
    let Outcome::Accepted { evidence, .. } = produce(&defs, &g, base(&g, &TOOL), i) else {
        panic!("the original assertion must close")
    };

    // The new declaration changes the public goal digest, and the rename
    // changes its obligation ID. Neither changes the witness search input.
    let renamed = SOURCE
        .replace("check_value", "renamed")
        .replace("{ 4 }", "{ 5 }");
    let (g, defs, i, new_key) = assertion(&renamed);
    assert_eq!(key, new_key);
    let b = base(&g, &TOOL);
    let original: Certificate = serde_json::from_slice(&evidence).unwrap();
    assert_ne!(original.base, b);
    assert_ne!(original.id, g.bundle.goal_names[i].id);
    assert_ne!(original.goal, g.bundle.goal_names[i].digest);
    assert!(!replay(&defs, &g, b, i, &evidence).accepted());
    let temp = crate::native::WorkDir::create(&std::env::temp_dir()).unwrap();
    let dir = witness_cache::directory(temp.path());
    let slot = dir.join(key.to_hex());
    std::fs::create_dir(&slot).unwrap();
    let path = slot.join("evidence");
    std::fs::write(&path, &evidence).unwrap();
    let attempt = || witness_cache::attempt(Some(&dir), key, &defs, &g, b, i);
    let (hit, usage) = attempt();
    assert_eq!(usage.status, CacheStatus::Hit);
    assert!(!usage.searched);
    assert_eq!(usage.replays, 1);
    let Outcome::Accepted {
        evidence: rebound,
        cached: true,
        ..
    } = hit
    else {
        panic!("an unchanged statement should replay")
    };
    let Outcome::Accepted { evidence: cold, .. } = produce(&defs, &g, b, i) else {
        panic!("cold production should succeed")
    };
    assert_eq!(rebound, cold);

    // Rebinding cannot repair noncanonical input or supply missing weights.
    let mut missing = original;
    missing.weights.pop().unwrap();
    for bad in [
        evidence.clone().into_iter().chain([b' ']).collect(),
        missing.encode().unwrap(),
    ] {
        std::fs::write(&path, bad).unwrap();
        let (repaired, usage) = attempt();
        assert_eq!(usage.status, CacheStatus::Rejected);
        assert!(usage.searched && usage.stored && repaired.accepted());
        assert_eq!(std::fs::read(&path).unwrap(), cold);
    }

    // Changing a transitive spec body leaves the printed goal unchanged.
    // Force a cache collision and ensure the false proposition stays open.
    let false_source = renamed.replace("{ x + 1 }", "{ x + 2 }");
    let (bad, bad_defs, j, bad_key) = assertion(&false_source);
    assert_eq!(
        g.bundle.goal_names[i].statement,
        bad.bundle.goal_names[j].statement
    );
    assert_ne!(key, bad_key);
    let bad_slot = dir.join(bad_key.to_hex());
    std::fs::create_dir(&bad_slot).unwrap();
    std::fs::write(bad_slot.join("evidence"), evidence).unwrap();
    let (refused, usage) =
        witness_cache::attempt(Some(&dir), bad_key, &bad_defs, &bad, base(&bad, &TOOL), j);
    assert_eq!(usage.status, CacheStatus::Rejected);
    assert!(usage.searched && !usage.stored);
    assert!(!refused.accepted());
    assert!(!bad_slot.join("evidence").exists());
}
