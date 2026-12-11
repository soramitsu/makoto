//! [0.2] `makoto-linear/4` (A3 §5): the profile identity, its selection by the Ukehi rule
//! version, and per rule a supported goal, a false goal and malformed evidence (AGENTS.md).
use super::*;
use makoto_front::{check_linked_package_as, LanguageProfile};
use ukehi::Rules;

/// The goals of a hand-built or front-end Core program under the given rules.
pub(super) fn generated(p: &makoto_core::Program, rules: Rules) -> (Generated, DefinitionBodies) {
    let definitions = DefinitionBodies::from_program(p).unwrap();
    let obligations = ukehi::enumerate_with(p, rules).unwrap_or_else(|d| panic!("{d:#?}"));
    let bundle = ukehi::emit(p, &obligations).unwrap_or_else(|d| panic!("{d:#?}"));
    let spec_fns = p
        .spec_fns
        .iter()
        .map(|sf| prove::SpecFnSite {
            lean: format!("MakotoPkg.m_{}.sf_{}", sf.name.module, sf.name.name),
            source: sf.name.to_string(),
            span: sf.span,
            recursive: sf.recursive,
        })
        .collect();
    let g = Generated { obligations, bundle, store: Default::default(), spec_fns };
    check_definitions(&g, &definitions).unwrap();
    (g, definitions)
}

/// A 0.2 source program through the 0.2 front end and the 0.2 validator, under rules version 2.
pub(super) fn generate_02(source: &str) -> (Generated, DefinitionBodies) {
    let files = [("src/main.mkt", source.as_bytes())];
    let options = makoto_front::Options { package: "proofs".into(), granted: None };
    let p = check_linked_package_as(LanguageProfile::V0_2, &files, &options, &[])
        .unwrap_or_else(|ds| panic!("{}", ds.render(&makoto_front::source_map(&files))))
        .program;
    makoto_validate::validate(&p).unwrap_or_else(|d| panic!("{d:#?}"));
    generated(&p, Rules::V2)
}


fn target(g: &Generated, class: Class) -> usize {
    let cases = g
        .obligations
        .list
        .iter()
        .enumerate()
        .filter(|(_, o)| o.item == "main::test" && o.class == class)
        .map(|(i, _)| i)
        .collect::<Vec<_>>();
    let [i] = cases.as_slice() else { panic!("expected a single target obligation: {cases:?}") };
    *i
}

fn decode(bytes: &[u8]) -> Certificate {
    serde_json::from_slice(bytes).unwrap()
}

fn copy(cert: &Certificate) -> Certificate {
    decode(&cert.encode().unwrap())
}

/// The producer's evidence for goal `i`, replayed, with the version 4 profile.
fn accepted(g: &Generated, defs: &DefinitionBodies, i: usize) -> Certificate {
    let base = base(g, &Digest([7; 32]));
    let Outcome::Accepted { evidence, .. } = produce(defs, g, base, i) else {
        panic!("{}: {:?}", g.obligations.list[i].id, produce(defs, g, base, i))
    };
    let cert = decode(&evidence);
    assert_eq!(cert.profile, PROFILE_4);
    let replayed = replay(defs, g, base, i, &evidence);
    assert!(matches!(&replayed, Outcome::Accepted { evidence: e, .. } if *e == evidence), "{replayed:?}");
    cert
}

fn no_evidence(g: &Generated, defs: &DefinitionBodies, i: usize) {
    let result = produce(defs, g, base(g, &Digest([7; 32])), i);
    assert!(matches!(result, Outcome::Open { reason: OpenReason::NoEvidence, .. }), "{result:?}");
}

/// Malformed evidence: a dropped weight, and the same weights without the preparation.
fn malformed(g: &Generated, defs: &DefinitionBodies, i: usize, cert: &Certificate) {
    let mut bad = copy(cert);
    bad.weights.pop().expect("nontrivial proof");
    rejected(g, defs, i, &bad);
    if cert.prepared {
        let mut bad = copy(cert);
        bad.prepared = false;
        rejected(g, defs, i, &bad);
    }
}

/// A supported 0.2 goal, its malformed evidence, and the false goal of `changed` with the same
/// obligation id: its rebound evidence is rejected and the producer finds none.
fn exercise(source: &str, changed: &str, class: Class, prepared: bool) -> Certificate {
    let (g, defs) = generate_02(source);
    let i = target(&g, class);
    let cert = accepted(&g, &defs, i);
    assert_eq!(cert.prepared, prepared, "{}", g.obligations.list[i].id);
    malformed(&g, &defs, i, &cert);
    let (other, other_defs) = generate_02(changed);
    let j = target(&other, class);
    assert_eq!(other.obligations.list[j].id, g.obligations.list[i].id);
    let mut rebound = copy(&cert);
    rebound.base = base(&other, &Digest([7; 32]));
    rebound.goal = other.bundle.goal_names[j].digest;
    rejected(&other, &other_defs, j, &rebound);
    no_evidence(&other, &other_defs, j);
    cert
}

/// A hand-built goal in place of obligation `i` (for shapes the 0.2 front end does not yet
/// produce): supported, malformed, and the false goal.
fn exercise_goal(source: &str, goal: ukehi::Goal, false_goal: ukehi::Goal, prepared: bool) {
    let (mut g, defs) = generate_02(source);
    let i = 0;
    g.obligations.list[i].goal = goal;
    let cert = accepted(&g, &defs, i);
    assert_eq!(cert.prepared, prepared);
    malformed(&g, &defs, i, &cert);
    g.obligations.list[i].goal = false_goal;
    rejected(&g, &defs, i, &cert);
    no_evidence(&g, &defs, i);
}

#[test]
fn rules_version_two_selects_makoto_linear_4() {
    let v3 = identity_of(Version::V3);
    assert_eq!(v3, identity());
    assert_eq!((v3.kernel.version.as_str(), v3.portfolio.as_str()), ("3", PORTFOLIO));
    assert_eq!((v3.ukehi_rules, v3.saniwa_profile.as_str()), (ukehi::RULE_VERSION, PROFILE));
    let v4 = identity_of(Version::V4);
    assert_eq!((v4.kernel.version.as_str(), v4.portfolio.as_str()), ("4", PORTFOLIO_4));
    assert_eq!((v4.ukehi_rules, v4.saniwa_profile.as_str()), (ukehi::RULE_VERSION_2, PROFILE_4));
    assert_eq!((v4.prelude, v4.proof_library, v4.build), (v3.prelude, v3.proof_library, v3.build));
    assert_eq!(
        crate::proof_profile::Profile::named(PROFILE_4),
        crate::proof_profile::Profile::named(PROFILE)
    );
    assert!(crate::proof_profile::Profile::named(PROFILE_4).is_some());

    // A 0.1 goal list keeps the version 3 profile and certificate bytes (no `prepared`).
    let (g1, d1) = super::generate("fn test(x: u8) -> u8 requires x < 9 { x + 1 }\nfn main() {}");
    assert_eq!(Version::of(&g1), Version::V3);
    let i = target(&g1, Class::Overflow);
    let b1 = base(&g1, &Digest([7; 32]));
    let Outcome::Accepted { evidence, .. } = produce(&d1, &g1, b1, i) else { panic!() };
    assert!(!String::from_utf8(evidence.clone()).unwrap().contains("prepared"));
    let mut cert = decode(&evidence);
    assert_eq!(cert.profile, PROFILE);
    cert.profile = PROFILE_4.into();
    rejected(&g1, &d1, i, &cert);
    cert.profile = PROFILE.into();
    cert.prepared = true;
    rejected(&g1, &d1, i, &cert);

    // The same program under rules version 2 is replayed only under version 4.
    let (g2, d2) = generate_02("fn test(x: u8) -> u8 requires x < 9 { x + 1 }\nfn main() {}");
    assert_eq!(Version::of(&g2), Version::V4);
    let i = target(&g2, Class::Overflow);
    let mut cert = accepted(&g2, &d2, i);
    assert!(!cert.prepared, "no 0.2 shape: the version 3 translation");
    cert.profile = PROFILE.into();
    rejected(&g2, &d2, i, &cert);
}

const LIST_SET: &str = r#"
fn swap2(a: &mut u32, b: &mut u32) { }
fn test(v: &mut [u32], i: usize, j: usize)
    requires i < v.len() && j < v.len() && i != j
    ensures v.len() == old(v).len()
{
    swap2(&mut v[i], &mut v[j]);
}
fn main() {}
"#;

#[test]
fn element_write_backs_preserve_the_length() {
    exercise(LIST_SET, &LIST_SET.replace("old(v).len()", "old(v).len() + 1"), Class::Postcondition, true);
}

#[test]
fn element_write_backs_leave_other_elements() {
    let frame = LIST_SET.replace(
        "ensures v.len() == old(v).len()",
        "ensures forall |k in 0..v.len()| (k != i && k != j) ==> v[k] == old(v)[k]",
    );
    exercise(&frame, &frame.replace("(k != i && k != j)", "(k != i)"), Class::Postcondition, true);
}

const SPLICE: &str = r#"
fn touch(s: &mut [u8]) { }
fn test(v: &mut [u8], lo: usize, hi: usize)
    requires lo <= hi && hi <= v.len()
    ensures v.len() == old(v).len()
{
    touch(&mut v[lo..hi]);
}
fn main() {}
"#;

#[test]
fn range_write_backs_preserve_the_length() {
    exercise(SPLICE, &SPLICE.replace("old(v).len()", "old(v).len() + 1"), Class::Postcondition, true);
}

#[test]
fn range_write_backs_leave_the_outer_intervals() {
    let frame = SPLICE.replace(
        "ensures v.len() == old(v).len()",
        "ensures forall |k in 0..v.len()| (k < lo || hi <= k) ==> v[k] == old(v)[k]",
    );
    exercise(&frame, &frame.replace("hi <= k)", "hi <= k + 1)"), Class::Postcondition, true);
}

const BUMP: &str = r#"
fn bump(s: &mut [u8])
    requires s.len() > 0 && s[0] < 255
    ensures s[0] == old(s)[0] + 1
{
    s[0] = s[0] + 1;
}
fn test(v: &mut [u8], lo: usize, hi: usize)
    requires lo < hi && hi <= v.len() && v[lo] < 255
    ensures v[lo] == old(v)[lo] + 1
{
    bump(&mut v[lo..hi]);
}
fn main() {}
"#;

#[test]
fn range_write_backs_read_the_middle_interval_from_the_callee() {
    exercise(BUMP, &BUMP.replace("old(v)[lo] + 1\n", "old(v)[lo] + 2\n"), Class::Postcondition, true);
}

#[test]
fn range_snapshots_read_through_the_slice() {
    exercise(BUMP, &BUMP.replace("v[lo] < 255", "v[lo] < 256"), Class::Precondition, true);
}

const DISJOINT: &str = r#"
fn two(a: &mut [u8], b: &mut [u8]) { }
fn test(v: &mut [u8], a: usize, b: usize, c: usize)
    requires a <= b && b <= c && c <= v.len()
{
    two(&mut v[a..b], &mut v[b..c]);
}
fn main() {}
"#;

#[test]
fn disjoint_ranges_refute_the_negated_disjunction() {
    exercise(DISJOINT, &DISJOINT.replace("&mut v[a..b]", "&mut v[a..c]"), Class::Disjoint, false);
}

const WIDE: &str = r#"
fn test(x: u128, y: u128) -> u128
    requires x <= 1000
{
    x + y / 2
}
fn main() {}
"#;

#[test]
fn wide_constants_bound_u128_arithmetic() {
    let cases = |source: &str| {
        let (g, _) = generate_02(source);
        g.obligations.list.iter().filter(|o| o.item == "main::test" && o.class == Class::Overflow).count()
    };
    assert_eq!(cases(WIDE), 1);
    exercise(WIDE, &WIDE.replace("x <= 1000", "x >= 1000"), Class::Overflow, true);
}

const PRODUCT: &str = r#"
fn test(a: u128, b: u128) -> u128
    requires a <= 18446744073709551615 && b <= 18446744073709551615
{
    a * b
}
fn main() {}
"#;

#[test]
fn products_of_bounded_factors_stay_in_range() {
    exercise(
        PRODUCT,
        &PRODUCT.replace("b <= 18446744073709551615", "b <= 18446744073709551618"),
        Class::Overflow,
        true,
    );
    // u64 operands widened to u128: the bounds come through the cast equations.
    let (g, defs) = generate_02(
        "fn test(a: u64, b: u64) -> u128 { (a as u128) * (b as u128) }\nfn main() {}",
    );
    let products = g
        .obligations
        .list
        .iter()
        .enumerate()
        .filter(|(_, o)| o.item == "main::test" && o.class == Class::Overflow)
        .map(|(i, _)| accepted(&g, &defs, i))
        .filter(|cert| cert.prepared)
        .count();
    assert!(products >= 1);
}

const TAGS: &str = r#"
enum Shape { Circle(u32), Square(u32, u32), Empty }
fn test(s: Shape) -> u32 {
    match s { Shape::Circle(r) => r, Shape::Square(a, b) => a, Shape::Empty => 0 }
}
fn main() {}
"#;

#[test]
fn tags_range_over_the_variants() {
    use ukehi::term::{disj, eq, int, Bv, Carrier, Term};
    let s = Bv::new("x0_s");
    let tag = || ukehi::term::app1("MakotoPkg.m_main.tag_Shape", s.var());
    let goal = |claim: Term| ukehi::Goal {
        binders: vec![ukehi::GoalBinder {
            bv: s.clone(),
            carrier: Carrier::Named { module: "main".into(), name: "Shape".into() },
            source: "s".into(),
        }],
        hyps: vec![],
        claim,
    };
    exercise_goal(
        TAGS,
        goal(disj(vec![eq(tag(), int(0)), eq(tag(), int(1)), eq(tag(), int(2))])),
        goal(disj(vec![eq(tag(), int(0)), eq(tag(), int(1))])),
        true,
    );
}

#[test]
fn vec_length_stays_within_the_capacity() {
    // The 0.2 front end and Ukehi do not yet produce `Vec` goals (L4, L6): the goal is built
    // from the A1 §11.3 `wf` text, over a structure-carried binder.
    use ukehi::term::{app1, int, le, seq_len, Bv, Carrier, Term};
    let v = Bv::new("x0_v");
    let elems = || Term::Proj(Box::new(v.var()), "elems".into());
    let cap = || app1("Makoto.V2.cap", v.var());
    let goal = |bound: i64| ukehi::Goal {
        binders: vec![ukehi::GoalBinder {
            bv: v.clone(),
            carrier: Carrier::Named { module: "main".into(), name: "V".into() },
            source: "v".into(),
        }],
        hyps: vec![ukehi::Hyp {
            term: ukehi::term::and(le(seq_len(elems()), cap()), le(cap(), int(10))),
            origin: "wf".into(),
        }],
        claim: le(int(bound), cap()),
    };
    // The capacity bounds a length, which is never negative. The version 3 abstraction
    // already makes `len v.elems` and `cap v` integer atoms with a non-negative length, so
    // A3's Vec rule needs no preparation.
    exercise_goal(TAGS, goal(0), goal(1), false);
}
