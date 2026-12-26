//! A premise may equate a predicate with the claim at a shifted argument. Opening the
//! quantifiers of both must not let the premise about `t + 1` prove the claim about `t`.

mod common;

use std::fs;

const PACKAGE: &str = "[package]\nname = \"shifted\"\nversion = \"0.1.0\"\nedition = \"2027\"\n\n[toolchain]\nmakoto = \"0.2.0\"\nproof_profile = \"makoto-linear/4\"\n\n[library]\nmodules = [\"shifted\"]\n";

const PREDICATES: &str = "\
pub spec fn avoids(n: int, t: int) -> bool { forall |i in 0..n| i != t }
pub spec fn small(t: int, u: int) -> bool { t <= u }
pub spec fn guarded(n: int, t: int, u: int) -> bool { small(t, u) == avoids(n, t + 1) }
";

/// The lemmas `direct`, `folded`, `one_predicate` and `called` are false for n = 2, t = 0, u = -1.
const LEMMAS: &str = "\
pub lemma direct(n: int, t: int, u: int)
    requires (t <= u) == avoids(n, t + 1)
    requires u < t
    ensures avoids(n, t)
{}
pub lemma folded(n: int, t: int, u: int)
    requires small(t, u) == avoids(n, t + 1)
    requires u < t
    ensures avoids(n, t)
{}
pub lemma one_predicate(n: int, t: int, u: int)
    requires guarded(n, t, u) && u < t
    ensures avoids(n, t)
{}
lemma same(n: int, t: int, u: int)
    requires guarded(n, t, u)
    ensures small(t, u) == avoids(n, t + 1)
{}
pub lemma called(n: int, t: int, u: int)
    requires guarded(n, t, u) && u < t
    ensures avoids(n, t)
{
    same(n, t, u);
}
pub lemma honest(n: int, t: int, u: int)
    requires small(t, u) == avoids(n, t)
    requires t <= u
    ensures avoids(n, t)
{}
";

#[test]
fn a_premise_about_the_next_argument_does_not_prove_the_claim() {
    let dir = common::Dir::new("shifted-claim");
    fs::create_dir(dir.path().join("src")).unwrap();
    fs::write(dir.path().join("Kamotsu.toml"), PACKAGE).unwrap();
    fs::write(dir.path().join("src/shifted.mkt"), "fn id(x: usize) -> usize ensures result == x { x }\n").unwrap();
    fs::write(dir.path().join("src/shifted.spec.mkt"), PREDICATES).unwrap();
    fs::write(dir.path().join("src/shifted.proof.mkt"), LEMMAS).unwrap();
    let run = common::kamotsu_without_lean(dir.path(), &["proof-coverage", "--report", "report.json"]);
    let report = fs::read(dir.path().join("report.json")).unwrap_or_else(|_| panic!("{}", run.summary()));
    let report: serde_json::Value = serde_json::from_slice(&report).unwrap();
    let ids = |replayed: bool| -> Vec<&str> {
        let goals = report["obligations"].as_array().unwrap().iter();
        goals.filter(|g| g["replayed"] == replayed).map(|g| g["id"].as_str().unwrap()).collect()
    };
    let mut open = ids(false);
    open.sort_unstable();
    let ensures = |name: &str| format!("shifted::{name}#d.lemma.1");
    assert_eq!(open, ["called", "direct", "folded", "one_predicate"].map(ensures));
    let proved = ids(true);
    for name in ["honest", "same"] {
        assert!(proved.contains(&ensures(name).as_str()), "{proved:?}");
    }
}
