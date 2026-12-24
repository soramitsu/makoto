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
    let spec_fns = p.spec_fns.iter().map(prove::SpecFnSite::from).collect();
    let g = Generated { closed_tests: None, obligations, bundle, store: Default::default(), spec_fns };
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
    accepted_under(g, defs, i, PROFILE_4)
}

fn accepted_under(g: &Generated, defs: &DefinitionBodies, i: usize, profile: &str) -> Certificate {
    let base = base(g, &Digest([7; 32]));
    let Outcome::Accepted { evidence, .. } = produce(defs, g, base, i) else {
        panic!("{}: {:?}", g.obligations.list[i].id, produce(defs, g, base, i))
    };
    let cert = decode(&evidence);
    assert_eq!(cert.profile, profile);
    let replayed = replay(defs, g, base, i, &evidence);
    assert!(matches!(&replayed, Outcome::Accepted { evidence: e, .. } if *e == evidence), "{replayed:?}");
    cert
}

fn no_evidence(g: &Generated, defs: &DefinitionBodies, i: usize) {
    let result = produce(defs, g, base(g, &Digest([7; 32])), i);
    assert!(matches!(result, Outcome::Open { reason: OpenReason::NoEvidence, .. }), "{result:?}");
}

/// Check an incorrect weight count and omission of the preparation flag.
fn malformed(g: &Generated, defs: &DefinitionBodies, i: usize, cert: &Certificate) {
    let mut bad = copy(cert);
    if bad.weights.pop().is_none() {
        bad.weights.push(vec![1]);
    }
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

#[test]
fn joined_lengths_after_repeated_slice_and_box_calls() {
    let source = r#"
fn put(a: &mut [u8], b: &[u8], c: &mut [u8], z: Box<u8>)
    requires a.len() > 0
    requires b.len() > 0
    requires c.len() > 0
{
    a[0] = b[0];
    c[0] = *z;
}

fn fill(p: &mut [u8; 4], q: &mut [u8; 5], r: &mut [u8; 6], i: usize, x: u8)
    uses alloc
    ensures p.len() == 4
    ensures q.len() == 5
    ensures r.len() == 6
{
    if i < 3 {
        match box_try_new(x) {
            Some(z) => { put(&mut p[i..3], &q[i..4], &mut r[i..5], z); }
            None => {}
        }
        match box_try_new(x) {
            Some(z) => { put(&mut p[i..4], &q[i..4], &mut r[i..5], z); }
            None => {}
        }
        match box_try_new(x) {
            Some(z) => { put(&mut r[i..4], &q[i..3], &mut p[i..3], z); }
            None => {}
        }
        match box_try_new(x) {
            Some(z) => { put(&mut q[i..3], &p[i..4], &mut r[i..4], z); }
            None => {}
        }
    }
}

fn main() {}
"#;
    let (g, defs) = generate_02(source);
    let (bad, other) = generate_02(&source.replace("r.len() == 6", "r.len() == 7"));
    for n in [1, 3] {
        let id = format!("main::fill#s26.postcondition.{n}");
        let i = g.obligations.list.iter().position(|o| o.id == id).unwrap();
        let cert = accepted(&g, &defs, i);
        assert!(cert.prepared && matches!(cert.translation, Translation::Tree));
        malformed(&g, &defs, i, &cert);
        let mut incomplete = copy(&cert);
        incomplete.steps.pop();
        incomplete.weights.pop();
        rejected(&g, &defs, i, &incomplete);
        if n == 3 {
            assert_eq!(bad.obligations.list[i].id, id);
            let mut rebound = copy(&cert);
            rebound.base = base(&bad, &Digest([7; 32]));
            rebound.goal = bad.bundle.goal_names[i].digest;
            rejected(&bad, &other, i, &rebound);
            no_evidence(&bad, &other, i);
        }
    }
}

#[test]
fn joined_slice_reads_require_the_same_root_and_an_untouched_cell() {
    let source = r#"
fn put(a: &mut [u8], b: &[u8], c: &mut [u8], z: Box<u8>)
    requires a.len() > 0
    requires b.len() > 0
    requires c.len() > 0
{
    a[0] = b[0];
    c[0] = *z;
}

fn fill(p: &mut [u8; 8], q: &mut [u8; 9], r: &mut [u8; 10], i: usize, x: u8)
    uses alloc
    requires 1 <= i
    requires i <= 2
{
    if p[i + 0] < 20 {
        match box_try_new(x) {
            Some(z) => { put(&mut p[i + 1..i + 3], &q[i + 0..i + 2], &mut r[i + 2..i + 5], z); }
            None => {}
        }
        if p[i + 0] < 25 {
        } else {
            match box_try_new(x) {
                Some(z) => { put(&mut r[i + 0..i + 10], &p[i + 0..i + 1], &mut q[i + 0..i + 1], z); }
                None => {}
            }
        }
    } else {}
}
fn main() {}
"#;
    let (g, defs) = generate_02(source);
    let id = "main::fill#s26.bounds.2";
    let i = g.obligations.list.iter().position(|o| o.id == id).unwrap();
    let cert = accepted_under(&g, &defs, i, JOINED_READS);
    malformed(&g, &defs, i, &cert);
    let mut plain = copy(&cert);
    plain.profile = PROFILE_4.into();
    rejected(&g, &defs, i, &plain);

    // Removing any necessary link in the successful or failed allocation
    // path must prevent the checker from carrying this read across the call.
    let goal = &g.obligations.list[i].goal;
    let prepare = |goal: &ukehi::Goal| crate::native_proof::linear4::prepare_joined_reads(goal, &defs);
    // Cover, lower endpoint, order, upper limit, width, splice, both
    // merged versions, and the index aliases and read of that version.
    for j in [19, 22, 26, 27, 30, 31, 56, 58, 60, 61, 64, 66, 69] {
        let mut changed = goal.clone();
        changed.hyps.remove(j);
        assert!(prepare(&changed).is_err(), "missing hypothesis {j}");
    }

    // The helper can now overwrite the tested cell. Rebinding a good
    // certificate to the same source site cannot validate the bad arm.
    let (bad, other) = generate_02(&source.replace("if p[i + 0]", "if p[i + 1]"));
    assert_eq!(bad.obligations.list[i].id, id);
    let mut rebound = copy(&cert);
    rebound.base = base(&bad, &Digest([7; 32]));
    rebound.goal = bad.bundle.goal_names[i].digest;
    rejected(&bad, &other, i, &rebound);
    no_evidence(&bad, &other, i);
}

#[test]
fn joined_slice_reads_follow_both_branch_paths() {
    use ukehi::term::{Op, Term};

    // The write in the first arm starts after the observed cell. The
    // other write ends exactly there. Either allocation can be declined.
    let source = r#"
fn put(a: &mut [u8], b: &[u8], c: &mut [u8], z: Box<u8>)
    requires a.len() > 0
    requires b.len() > 0
    requires c.len() > 0
{
    a[0] = b[0];
    c[0] = *z;
}

fn fill(p: &mut [u8; 8], q: &mut [u8; 9], r: &mut [u8; 10], i: usize, x: u8)
    uses alloc
    requires 1 <= i
    requires i <= 2
{
    if p[i + 2] < 20 {
        if q[i + 0] < 10 {
            match box_try_new(x) {
                Some(z) => { put(&mut p[i + 3..i + 4], &q[i + 0..i + 2], &mut r[i + 2..i + 5], z); }
                None => {}
            }
        } else {
            match box_try_new(x) {
                Some(z) => { put(&mut p[i + 0..i + 2], &q[i + 0..i + 2], &mut r[i + 2..i + 5], z); }
                None => {}
            }
        }
        if p[i + 2] < 25 {
        } else {
            match box_try_new(x) {
                Some(z) => { put(&mut r[i + 0..i + 10], &p[i + 0..i + 1], &mut q[i + 0..i + 1], z); }
                None => {}
            }
        }
    } else {}
}
fn main() {}
"#;
    let (g, defs) = generate_02(source);
    let id = "main::fill#s43.bounds.2";
    let i = g.obligations.list.iter().position(|o| o.id == id).unwrap();
    let cert = accepted_under(&g, &defs, i, BRANCH_READS);
    malformed(&g, &defs, i, &cert);
    let mut other_rule = copy(&cert);
    other_rule.profile = JOINED_READS.into();
    rejected(&g, &defs, i, &other_rule);

    // Each join needs a cover in its own context. With either guarded
    // allocation cover removed the other arm cannot supply it.
    let goal = &g.obligations.list[i].goal;
    let mut covers = 0;
    for (n, h) in goal.hyps.iter().enumerate() {
        let term = match &h.term {
            Term::Infix(Op::Imp, _, body) => body.as_ref(),
            term => term,
        };
        if matches!(term, Term::Infix(Op::Or, ..)) {
            covers += 1;
            let mut changed = goal.clone();
            changed.hyps.remove(n);
            assert!(crate::native_proof::linear4::prepare_branch_reads(&changed, &defs).is_err());
        }
    }
    assert_eq!(covers, 3);

    // Overwriting the tested cell on just one branch invalidates the
    // implication even though the opposite path remains disjoint.
    for (from, to) in [("3..i + 4", "2..i + 4"), ("0..i + 2], &q", "0..i + 3], &q")] {
        let (bad, other) = generate_02(&source.replace(from, to));
        assert_eq!(bad.obligations.list[i].id, id);
        let mut rebound = copy(&cert);
        rebound.base = base(&bad, &Digest([7; 32]));
        rebound.goal = bad.bundle.goal_names[i].digest;
        rejected(&bad, &other, i, &rebound);
        no_evidence(&bad, &other, i);
    }
}

#[test]
fn joined_slice_reads_preserve_explicit_loop_frames() {
    let source = r#"
fn put(a: &mut [u8], b: &[u8], c: &mut [u8], z: Box<u8>)
    requires a.len() > 0
    requires b.len() > 0
    requires c.len() > 0
{
    a[0] = b[0];
    c[0] = *z;
}

fn fill(p0: &mut [u8; 8], p1: &mut [u8; 9], p2: &mut [u8; 10], i: usize, x: u8, j: usize)
    uses alloc
    requires i <= 3
    requires j <= 4
    requires p0[i + 0] < 20
    ensures p0[i + 0] < 25
{
    let mut n0 = j;
    while n0 > 0
        invariant n0 <= 4
        invariant p0[i + 0] == old(p0)[i + 0]
        decreases n0 as int
    {
        n0 = n0 - 1;
        match box_try_new(x) {
            Some(z) => {
                put(&mut p0[i + 1..i + 3], &p1[i + 0..i + 2], &mut p2[i + 2..i + 5], z);
            }
            None => {}
        }
    }
}

fn main() {}
"#;
    let (g, defs) = generate_02(source);
    let id = "main::fill#s1.invariant_preserved.2";
    let i = g.obligations.list.iter().position(|o| o.id == id).unwrap();
    let cert = accepted_under(&g, &defs, i, FRAME_READS);
    malformed(&g, &defs, i, &cert);
    let mut wrong = copy(&cert);
    wrong.profile = BRANCH_READS.into();
    rejected(&g, &defs, i, &wrong);

    // A claim cannot act as its own frame hypothesis. Moving the write
    // onto the guarded byte must also leave the invariant open.
    let goal = &g.obligations.list[i].goal;
    let mut changed = goal.clone();
    changed.hyps.retain(|h| !h.origin.ends_with("invariant 2 at the pre-head"));
    assert_eq!(changed.hyps.len() + 1, goal.hyps.len());
    assert!(crate::native_proof::linear4::prepare_frame_reads(&changed, &defs).is_err());
    let other = source.replace("i + 1..i + 3", "i + 0..i + 3");
    let (bad, other_defs) = generate_02(&other);
    assert_eq!(bad.obligations.list[i].id, id);
    let mut rebound = copy(&cert);
    rebound.base = base(&bad, &Digest([7; 32]));
    rebound.goal = bad.bundle.goal_names[i].digest;
    rejected(&bad, &other_defs, i, &rebound);
    no_evidence(&bad, &other_defs, i);
}

fn check_bounded_operation(source: &str, changed: &str, id: &str, profile: &str) {
    let (g, defs) = generate_02(source);
    let i = g.obligations.list.iter().position(|o| o.id == id).unwrap();
    let cert = accepted_under(&g, &defs, i, profile);
    malformed(&g, &defs, i, &cert);
    let mut wrong = copy(&cert);
    wrong.profile = if profile == OFFSET_FRAMES { FRAME_READS } else { OFFSET_FRAMES }.into();
    rejected(&g, &defs, i, &wrong);

    let (bad, other_defs) = generate_02(changed);
    assert_eq!(bad.obligations.list[i].id, id);
    let mut rebound = copy(&cert);
    rebound.base = base(&bad, &Digest([7; 32]));
    rebound.goal = bad.bundle.goal_names[i].digest;
    rejected(&bad, &other_defs, i, &rebound);
    no_evidence(&bad, &other_defs, i);
}

#[test]
fn joined_slice_reads_across_two_changing_counters() {
    let source = r#"
fn put(a: &mut [u8], b: &[u8], c: &mut [u8], z: Box<u8>)
    requires a.len() > 0
    requires b.len() > 0
    requires c.len() > 0
{
    a[0] = b[0];
    c[0] = *z;
}

fn fill(p0: &mut [u8; 14], p1: &mut [u8; 15], p2: &mut [u8; 16], i: usize, x: u8, j: usize)
    uses alloc
    requires i <= 3
    requires j <= 4
    requires p0[i + 0] < 20
    requires p2[i + 11] < 30
    ensures p0[i + 0] < 25
    ensures p2[i + 11] < 35
{
    let mut n0 = j;
    while n0 > 0
        invariant n0 <= 4
        invariant p0[i + 0] == old(p0)[i + 0]
        invariant p2[i + 11] == old(p2)[i + 11]
        decreases n0 as int
    {
        n0 = n0 - 1;
        let mut n1 = j;
        while n1 > 0
            invariant n1 <= 4
            invariant p0[i + 0] == old(p0)[i + 0]
            invariant p2[i + 11] == old(p2)[i + 11]
            decreases n1 as int
        {
            n1 = n1 - 1;
            let offset = i + n0;
            let idx = offset + n1;
            match box_try_new(x) {
                Some(z) => {
                    put(&mut p0[idx + 1..idx + 3], &p1[idx + 0..idx + 2], &mut p2[idx + 2..idx + 5], z);
                }
                None => {}
            }
        }
    }
}

fn main() {}

"#;
    let reversed = source.replace("i + n0", "n0 + i").replace("offset + n1", "n1 + offset");
    let (g, defs) = generate_02(&reversed);
    for (row, from, to) in [(2, "idx + 1", "idx + 0"), (3, "i + 11", "i + 10")] {
        let id = format!("main::fill#s6.invariant_preserved.{row}");
        let i = g.obligations.list.iter().position(|o| o.id == id).unwrap();
        accepted_under(&g, &defs, i, OFFSET_FRAMES);
        check_bounded_operation(source, &source.replace(from, to), &id, OFFSET_FRAMES);
    }
}

#[test]
fn signed_ranges_for_truncating_division() {
    let source = r#"
fn put(a: &mut [u8], b: &[u8], c: &mut [u8], z: Box<u8>)
    requires a.len() > 0
    requires b.len() > 0
    requires c.len() > 0
{
    a[0] = b[0];
    c[0] = *z;
}

fn fill(p0: &mut [u8; 11], p1: &mut [u8; 13], p2: &mut [u8; 15], i: usize, x: u8, j: usize, c0: i64, c1: i64, c2: i64, c3: i64)
    uses alloc
    requires i <= 2
    requires j <= 2
    requires -7 <= c0
    requires c0 <= -5
    requires 2 <= c1
    requires c1 <= 2
    requires 6 <= c2
    requires c2 <= 6
    requires 10 <= c3
    requires c3 <= 10
{
    let mut n0 = i;
    while n0 > 0
        invariant n0 <= 2
        decreases n0 as int
    {
        n0 = n0 - 1;
        let a0 = n0 as i64;
        let a1 = c0 / c1;
        let a2 = c0 % c1;
        let a3 = a1 + c2;
        let a4 = a2 + c2;
        let k0 = a3 as usize;
        let k1 = c3 as usize;
        let k2 = a4 as usize;
        let k3 = c3 as usize;
        let k4 = a0 as usize;
        let k5 = c3 as usize;
        match box_try_new(x) {
            Some(z) => {
                put(&mut p0[k0..k1], &p1[k2..k3], &mut p2[k4..k5], z);
            }
            None => {}
        }
    }
}

fn main() {}
"#;
    let nested = source.replace("let a3 = a1 + c2;", "let q = a1 / c1; let a3 = q + c2;");
    let bad = nested.replace("6 <= c2", "0 <= c2");
    check_bounded_operation(&nested, &bad, "main::fill#s11.overflow.1", SIGNED_RANGES);
    // -7 / 2 truncates to -3. Adding two can leave a negative endpoint.
    let changed = source.replace("6 <= c2", "2 <= c2");
    check_bounded_operation(source, &changed, "main::fill#s10.overflow.1", SIGNED_RANGES);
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

#[test]
fn arbitrary_precision_operations_check_their_actual_domains() {
    for (function, guard, false_guard, class) in [
        ("fn test(x: BigUint, y: BigUint) -> BigUint requires y <= x { x - y }", "y <= x", "y > x", Class::Overflow),
        ("fn test(x: BigInt) -> BigUint requires x >= 0 { x as BigUint }", "x >= 0", "x < 0", Class::Overflow),
        ("fn test(x: BigInt, y: BigInt) -> BigInt requires y != 0 { x / y }", "y != 0", "y == 0", Class::DivZero),
        ("fn test(x: BigUint, y: BigUint) -> BigUint requires y != 0 { x % y }", "y != 0", "y == 0", Class::DivZero),
        ("fn test(x: BigInt) -> u8 requires 0 <= x <= 255 { x as u8 }", "255", "256", Class::Overflow),
    ] {
        let program = format!("{function}\nfn main() {{}}");
        exercise(&program, &program.replace(guard, false_guard), class, false);
    }
}

#[test]
fn arbitrary_precision_shifted_distance_has_no_implicit_machine_bounds() {
    let source = r#"
fn test(x: BigInt) -> BigInt
    ensures result == x - 1606938044258990275541962092341162602522202993782792835301376
{
    x - 1606938044258990275541962092341162602522202993782792835301376
}
fn main() {}
"#;
    let changed = source.replacen("5301376", "5301377", 1);
    exercise(source, &changed, Class::Postcondition, false);
}

#[test]
fn arbitrary_precision_examples_replay_only_the_checked_contract() {
    use num_bigint::BigInt;
    for (ty, x) in [("BigInt", BigInt::from(-1) << 200usize), ("BigUint", BigInt::from(1) << 200usize)] {
        let compile = |claim: &str| {
            let square = &x * &x;
            let spec = format!(
                "pub fn square(x: {ty}) -> {ty} ensures result == x * x;\nexample square({x}) {claim} {square};"
            );
            let body = format!("pub fn square(x: {ty}) -> {ty} {{ x * x }}");
            let files = [
                ("src/main.mkt", b"mod data; fn main() {}".as_slice()),
                ("src/data.spec.mkt", spec.as_bytes()),
                ("src/data.mkt", body.as_bytes()),
            ];
            let options = makoto_front::Options { package: "examples".into(), granted: None };
            let p = check_linked_package_as(LanguageProfile::V0_2, &files, &options, &[]).unwrap().program;
            generated(&p, Rules::V2)
        };
        let (g, defs) = compile("admits");
        let i = g.obligations.list.iter().rposition(|o| o.class == Class::Example).unwrap();
        let statement = &g.bundle.goal_names[i].statement;
        assert!(statement.contains(&x.magnitude().to_string()) && statement.contains('*'));
        let cert = accepted(&g, &defs, i);
        assert!(matches!(cert.translation, Translation::Computed));
        malformed(&g, &defs, i, &cert);

        let (other, other_defs) = compile("forbids");
        let mut forged = copy(&cert);
        forged.base = base(&other, &Digest([7; 32]));
        forged.goal = other.bundle.goal_names[i].digest;
        rejected(&other, &other_defs, i, &forged);
        no_evidence(&other, &other_defs, i);
    }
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
    let source = "fn test(v: &Vec<u8>) { assert v.len() <= capacity(v); }\nfn main() {}";
    exercise(source, &source.replace(" <= ", " < "), Class::Assert, false);
    // Also exercise the lower bound derived transitively from A1 §11.3 wf.
    use ukehi::term::{app1, int, le, seq_len, Bv, Carrier, Term};
    let v = Bv::new("x0_v");
    let elems = || Term::Proj(Box::new(v.var()), "elems".into());
    let cap = || app1("Makoto.V2.cap", v.var());
    let goal = |bound: i64| ukehi::Goal {
        binders: vec![ukehi::GoalBinder {
            bv: v.clone(),
            carrier: Carrier::Vector(Box::new(Carrier::Int)),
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

#[test]
fn guarded_host_writes_preserve_only_the_outside_bytes() {
    let source = r#"
fn test() uses net {
    let mut out: [u8; 16] = [9u8; 16];
    let r: i64 = os_recv(-1, &mut out, 4, 8, u64::MAX);
    assert out[12] == 9;
}
fn main() {}
"#;
    exercise(source, &source.replace("out[12]", "out[11]"), Class::Assert, true);
}

#[test]
fn guarded_push_requires_a_success_path_and_the_correct_index() {
    let source = r#"
fn test() uses alloc {
    let mut xs: Vec<u32> = vec_new();
    let answer = xs.try_push(32);
    match answer {
        Ok(_) => { let n: u32 = xs[0]; }
        Err(_) => {}
    }
}
fn main() {}
"#;
    let (g, defs) = generate_02(source);
    let i = target(&g, Class::Bounds);
    let b = base(&g, &Digest([7; 32]));
    let outcome = produce(&defs, &g, b, i);
    let Outcome::Accepted { evidence, .. } = &outcome else { panic!("{outcome:?}") };
    let cert = decode(evidence);
    assert_eq!(cert.profile, GUARDED_PUSH);
    assert!(cert.prepared);
    assert!(matches!(replay(&defs, &g, b, i, evidence), Outcome::Accepted { .. }));
    malformed(&g, &defs, i, &cert);
    for wrong in [PROFILE_4, CONTIGUOUS, "makoto-linear/4-guarded-push/2"] {
        let mut edited = copy(&cert);
        edited.profile = wrong.into();
        rejected(&g, &defs, i, &edited);
    }

    for changed in [
        source.replace("xs[0]", "xs[1]"),
        source.replace("Ok(_) => { let n: u32 = xs[0]; }\n        Err(_) => {}", "Ok(_) => {}\n        Err(_) => { let n: u32 = xs[0]; }"),
        source.replace("match answer", "let n: u32 = xs[0]; match answer").replace("Ok(_) => { let n: u32 = xs[0]; }", "Ok(_) => {}"),
    ] {
        let (other, other_defs) = generate_02(&changed);
        let j = target(&other, Class::Bounds);
        let mut edited = copy(&cert);
        edited.base = base(&other, &Digest([7; 32]));
        edited.id = other.obligations.list[j].id.clone();
        edited.goal = other.bundle.goal_names[j].digest;
        rejected(&other, &other_defs, j, &edited);
        no_evidence(&other, &other_defs, j);
    }
}

#[test]
fn guarded_data_checks_both_boolean_arms_and_rebinds_the_original_claim() {
    let source = r#"
fn test(b: u8) -> Result<u64, u8>
    ensures is_ok(result) <==> b >= 48 && b <= 57
    ensures is_ok(result) ==> unwrap_spec(result) == b - 48
{
    if b < 48 || b > 57 { Err(0) } else { Ok((b - 48) as u64) }
}
fn main() {}
"#;
    let (g, defs) = generate_02(source);
    let mut count = 0;
    for (i, ob) in g.obligations.list.iter().enumerate() {
        if ob.class != Class::Postcondition {
            continue;
        }
        let b = base(&g, &Digest([7; 32]));
        let outcome = produce(&defs, &g, b, i);
        let Outcome::Accepted { evidence, .. } = &outcome else {
            panic!("{}: {outcome:?}", ob.id);
        };
        let cert = decode(evidence);
        assert_eq!(cert.profile, GUARDED_DATA);
        assert!(cert.prepared);
        assert!(matches!(replay(&defs, &g, b, i, evidence), Outcome::Accepted { .. }));
        malformed(&g, &defs, i, &cert);
        for profile in [PROFILE_4, CLOSED_CONSTRUCTOR, "makoto-linear/4-guarded-data/2"] {
            let mut bad = copy(&cert);
            bad.profile = profile.into();
            rejected(&g, &defs, i, &bad);
        }
        let changed = if count == 0 {
            source.replace("b <= 57", "b <= 56")
        } else {
            source.replace("== b - 48", "== b - 47")
        };
        let (other, other_defs) = generate_02(&changed);
        assert_eq!(other.obligations.list[i].id, ob.id);
        let mut forged = copy(&cert);
        forged.goal = other.bundle.goal_names[i].digest;
        forged.base = base(&other, &Digest([7; 32]));
        rejected(&other, &other_defs, i, &forged);
        no_evidence(&other, &other_defs, i);
        count += 1;
    }
    assert_eq!(count, 2);
}

#[test]
fn closed_constructor_checks_the_concrete_result_and_original_goal() {
    fn compile(spec: &str) -> (Generated, DefinitionBodies) {
        let body = "pub fn snapshot() -> Result<Snapshot, AllocError> { Err(AllocError {}) }";
        let files = [
            ("src/main.mkt", b"mod data; fn main() {}".as_slice()),
            ("src/data.spec.mkt", spec.as_bytes()),
            ("src/data.mkt", body.as_bytes()),
        ];
        let options = makoto_front::Options { package: "examples".into(), granted: None };
        let p = check_linked_package_as(LanguageProfile::V0_2, &files, &options, &[]).unwrap().program;
        generated(&p, Rules::V2)
    }
    let spec = "
        pub struct Snapshot { data: Vec<u8> }
        pub fn snapshot() -> Result<Snapshot, AllocError>
            ensures match result { Ok(s) => s.data.len() == 0, Err(_) => true, };
        example snapshot() admits Ok(Snapshot { data: [] });
        example snapshot() forbids Ok(Snapshot { data: [65] });";
    let (g, defs) = compile(spec);
    let b = base(&g, &Digest([7; 32]));
    let mut checked = 0;
    for (i, o) in g.obligations.list.iter().enumerate() {
        let produced = produce(&defs, &g, b, i);
        let Outcome::Accepted { evidence, .. } = &produced else { panic!("{}: {produced:?}", o.id) };
        assert!(matches!(replay(&defs, &g, b, i, evidence), Outcome::Accepted { .. }));
        let cert = decode(evidence);
        if cert.profile == CLOSED_CONSTRUCTOR {
            checked += 1;
            assert!(cert.prepared);
            malformed(&g, &defs, i, &cert);
            for profile in [PROFILE_4, HOST_EQUALITY, "makoto-linear/4-closed-constructor/2"] {
                let mut wrong = copy(&cert);
                wrong.profile = profile.into();
                rejected(&g, &defs, i, &wrong);
            }
        }
    }
    assert!(checked > 0);
    let (bad, bad_defs) = compile(&spec.replace("forbids", "admits"));
    let j = bad.obligations.list.len() - 1;
    no_evidence(&bad, &bad_defs, j);
    let Outcome::Accepted { evidence, .. } = produce(&defs, &g, b, j) else { panic!() };
    let mut edited = decode(&evidence);
    edited.base = base(&bad, &Digest([7; 32]));
    edited.id = bad.obligations.list[j].id.clone();
    edited.goal = bad.bundle.goal_names[j].digest;
    rejected(&bad, &bad_defs, j, &edited);
}

#[test]
fn closed_constructor_refuses_wrong_helpers_arity_and_conditional_bindings() {
    use ukehi::term::{app, app1, eq, imp, int, Bv, Carrier, Term};
    let (_, defs) = generate_02(TAGS);
    let dt = defs.datatypes();
    let field = "MakotoPkg.m_main.field_Shape_0_0";
    let head = Term::Ctor { module: "main".into(), ty: "Shape".into(), variant: "Circle".into() };
    let value = app(head.clone(), vec![int(4)]);
    assert_eq!(dt.constructor_observation(field, &value), Some(int(4)));
    assert_eq!(dt.constructor_observation(field, &head), None);
    assert_eq!(dt.constructor_observation(field, &app(head, vec![int(4), int(3)])), None);
    for wrong in ["MakotoPkg.m_main.field_Shape_1_0", "MakotoPkg.m_other.field_Shape_0_0"] {
        assert_eq!(dt.constructor_observation(wrong, &value), None);
    }
    let x = Bv::new("x");
    let goal = ukehi::Goal {
        binders: vec![ukehi::GoalBinder {
            bv: x.clone(),
            carrier: Carrier::Named { module: "main".into(), name: "Shape".into() },
            source: "x".into(),
        }],
        hyps: vec![ukehi::Hyp { term: imp(Term::False, eq(x.var(), value)), origin: "inactive equation".into() }],
        claim: eq(app1(field, x.var()), int(4)),
    };
    assert!(crate::native_proof::linear4::prepare_constructor(&goal, &defs).is_err());
}

#[test]
fn guarded_data_requires_a_matching_success_guard() {
    let source = r#"
struct Request { method: u8, path: Vec<u8>, body: Vec<u8> }
fn bytes(b: &[u8]) -> Result<Vec<u8>, AllocError>
    uses alloc
    ensures is_ok(result) ==> unwrap_spec(result)@ == b@
{
    let mut v: Vec<u8> = vec_new();
    let reserved = vec_try_reserve(&mut v, b.len());
    if !reserved { return Err(AllocError); }
    vec_extend_from_slice(&mut v, &b);
    Ok(v)
}
fn test(method: u8, path: &[u8]) -> Result<Request, AllocError>
    uses alloc
    ensures match result {
        Ok(q) => q.method == method && q.path@ == path@ && q.body.len() == 0,
        Err(_) => true,
    }
{
    let p: Vec<u8> = bytes(&path)?;
    Ok(Request { method: method, path: p, body: vec_new() })
}
fn main() {}
"#;
    let (g, defs) = generate_02(source);
    let i = g.obligations.list.iter().rposition(|o|
        o.item == "main::test" && o.class == Class::Postcondition).unwrap();
    let returns: Vec<_> = g.obligations.list.iter().enumerate().filter_map(|(j, o)|
        (o.item == "main::bytes" && o.class == Class::Postcondition).then_some(j)).collect();
    assert_eq!(returns.len(), 2);
    for j in returns {
        let b = base(&g, &Digest([7; 32]));
        let outcome = produce(&defs, &g, b, j);
        let Outcome::Accepted { evidence, .. } = outcome else { panic!("{}: {outcome:?}", g.obligations.list[j].id) };
        assert!(matches!(replay(&defs, &g, b, j, &evidence), Outcome::Accepted { .. }));
    }
    let cert = accepted_under(&g, &defs, i, GUARDED_DATA);
    malformed(&g, &defs, i, &cert);
    // Reversing the input contract makes its equality unavailable on Ok.
    let edited = source.replace("ensures is_ok(result)", "ensures !is_ok(result)");
    let (bad, bad_defs) = generate_02(&edited);
    let j = bad.obligations.list.iter().position(|o| o.id == g.obligations.list[i].id).unwrap();
    no_evidence(&bad, &bad_defs, j);
    let mut wrong = copy(&cert);
    wrong.base = base(&bad, &Digest([7; 32]));
    wrong.goal = bad.bundle.goal_names[j].digest;
    rejected(&bad, &bad_defs, j, &wrong);
}

#[test]
fn guarded_data_follows_unconditional_views_in_a_returned_record() {
    let source = r#"
struct Response { status: u16, content_length: usize, body: Vec<u8> }
fn test(status: u16, text: &[u8]) -> Response
    uses alloc
    requires 100 <= status && status < 600
    ensures result.status == status || result.status == 503
    ensures 100 <= result.status && result.status < 600
    ensures result.content_length == result.body.len()
    ensures result.body.len() <= text.len()
{
    let mut body: Vec<u8> = vec_new();
    let reserved = vec_try_reserve(&mut body, text.len());
    if !reserved {
        return Response { status: 503, content_length: 0, body: body };
    }
    vec_extend_from_slice(&mut body, &text);
    let n: usize = body.len();
    Response { status: status, content_length: n, body: body }
}
fn main() {}
"#;
    let (g, defs) = generate_02(source);
    let i = g.obligations.list.iter().rposition(|o|
        o.item == "main::test" && o.class == Class::Postcondition).unwrap();
    let cert = accepted_under(&g, &defs, i, GUARDED_DATA);
    malformed(&g, &defs, i, &cert);
    let edited = source.replace("result.body.len() <= text.len()", "result.body.len() < text.len()");
    let (bad, bad_defs) = generate_02(&edited);
    let j = bad.obligations.list.iter().position(|o| o.id == g.obligations.list[i].id).unwrap();
    no_evidence(&bad, &bad_defs, j);
    let mut wrong = copy(&cert);
    wrong.base = base(&bad, &Digest([7; 32]));
    wrong.goal = bad.bundle.goal_names[j].digest;
    rejected(&bad, &bad_defs, j, &wrong);
}

#[test]
fn finite_collections_rebuild_support_and_reject_a_changed_lookup() {
    let source = r#"
spec fn initial() -> Map<Seq<u8>, Seq<u8>> {
    Map::empty().insert([107], [1]).insert([107], [2])
}
spec fn one() -> Set<u8> { Set::empty().insert(3).insert(3) }
fn main() {
    assert initial().get([107]) == Some([2]);
    assert initial().contains_key([107]);
    assert initial().remove([107]) == Map::empty();
    assert initial().dom().len() == 1;
    assert initial().remove([107]).get([107]) == None;
    assert one().insert(2).remove(3).contains(2);
    assert one().remove(3) == Set::empty();
    assert one().insert(2) == Set::empty().insert(2).insert(3);
    assert Map::empty::<int, bool>().insert(1, false).insert(2, true) ==
           Map::empty().insert(2, true).insert(1, false);
}
"#;
    let (g, defs) = generate_02(source);
    let b = base(&g, &Digest([7; 32]));
    let mut tested = false;
    let mut checked = 0;
    for (i, o) in g.obligations.list.iter().enumerate() {
        let produced = produce(&defs, &g, b, i);
        let Outcome::Accepted { evidence, .. } = &produced else { panic!("{}: {produced:?}", o.id) };
        assert!(matches!(replay(&defs, &g, b, i, evidence), Outcome::Accepted { .. }));
        let cert = decode(evidence);
        if cert.profile == FINITE_COLLECTIONS {
            checked += 1;
            assert!(cert.prepared);
            malformed(&g, &defs, i, &cert);
            for profile in [PROFILE_4, GUARDED_DATA, "makoto-linear/4-finite-collections/2"] {
                let mut wrong = copy(&cert);
                wrong.profile = profile.into();
                rejected(&g, &defs, i, &wrong);
            }
        }
        if !tested && o.class == Class::Assert {
            tested = true;
            assert_eq!(cert.profile, FINITE_COLLECTIONS);
            let (other, other_defs) = generate_02(&source.replace("Some([2])", "Some([1])"));
            no_evidence(&other, &other_defs, i);
            let mut forged = copy(&cert);
            forged.base = base(&other, &Digest([7; 32]));
            forged.goal = other.bundle.goal_names[i].digest;
            rejected(&other, &other_defs, i, &forged);
        }
    }
    assert!(tested && checked >= 9);
}

#[test]
fn finite_collections_leave_symbolic_keys_and_undefined_values_open() {
    let (g, defs) = generate_02("fn test(k: u8) {
        assert Map::empty::<u8, bool>().insert(k, true).get(3) == Some(true);
    } fn main() {}");
    no_evidence(&g, &defs, target(&g, Class::Assert));
    let (g, defs) = generate_02("fn test() {
        assert Map::empty::<int, int>().insert(1, 5 / 0).dom().len() == 1;
    } fn main() {}");
    no_evidence(&g, &defs, target(&g, Class::SpecWf));
}

/// The same ordered obligations have both an accepted receipt and an
/// independently checked false variant. The altered Core can still type-check.
#[test]
fn record_cases_regenerate_every_router_branch() {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/0.2/router");
    let package = crate::load(&path).unwrap();
    let (g, defs) = generated(package.program(), package.rules());
    let path = path.join("src");
    let read = |name| std::fs::read_to_string(path.join(name)).unwrap();
    let main = read("main.mkt");
    let body = read("router.mkt");
    let spec = read("router.spec.mkt");
    for (id, before, after) in [
        ("main::unmatched_requests_get_404#s4.assert.1", "assert resp.status == 404;", "assert resp.status == 403;"),
        ("router::serve#s11.postcondition.3", "add(&mut r, GET, &TEAPOT, teapot)", "add(&mut r, POST, &TEAPOT, teapot)"),
        ("router::respond#s12.postcondition.4", "ensures result.body.len() <= text.len()", "ensures result.body.len() < text.len()"),
        ("router::add#s4.postcondition.1", "ensures is_ok(result)\n        ==> r.routes.len()", "ensures is_err(result)\n        ==> r.routes.len()"),
        ("router::add#s17.postcondition.1", "method: method, path: p, handler: h", "method: 0, path: p, handler: h"),
        ("router::add#s17.postcondition.3", "== old(r).routes[k].method", "!= old(r).routes[k].method"),
        ("router::dispatch#s2.invariant_preserved.2", "== req.method && same_bytes", "!= req.method && same_bytes"),
        ("router::dispatch#s16.postcondition.3", "req.method && same_bytes", "req.method || same_bytes"),
    ] {
        assert_eq!(main.matches(before).count() + body.matches(before).count(), 1);
        let m = main.replace(before, after);
        let b = body.replace(before, after);
        let files = [
            ("src/main.mkt", m.as_bytes()),
            ("src/router.mkt", b.as_bytes()),
            ("src/router.spec.mkt", spec.as_bytes()),
        ];
        let options = makoto_front::Options { package: "router".into(), granted: None };
        let core = check_linked_package_as(LanguageProfile::V0_2, &files, &options, &[]).unwrap().program;
        let (bad, bad_defs) = generated(&core, Rules::V2);
        let j = bad.obligations.list.iter().position(|o| o.id == id).unwrap();
        let goal = &bad.obligations.list[j].goal;
        assert!(crate::native_proof::linear4::prepare_records(goal, &bad_defs).is_err(), "{id}");

        let i = g.obligations.list.iter().position(|o| o.id == id).unwrap();
        // The normal portfolio can already discharge two of the cases
        // through guarded data. Exercise this interpretation on all eight.
        let prepared = crate::native_proof::linear4::prepare_records(&g.obligations.list[i].goal, &defs).unwrap();
        let key = base(&g, &Digest([7; 32]));
        let mut count = 0;
        let outcome = search_goal(&defs, &g, key, i, &prepared, Some(RECORD_CASES), &mut count);
        let Outcome::Accepted { evidence, .. } = outcome else { panic!("{id}: {outcome:?}") };
        assert!(count > 0);
        let cert = decode(&evidence);
        assert_eq!(cert.profile, RECORD_CASES);
        assert!(matches!(replay(&defs, &g, key, i, &evidence), Outcome::Accepted { .. }));
        malformed(&g, &defs, i, &cert);
        for profile in [PROFILE_4, "makoto-linear/4-record-cases/2"] {
            let mut other = copy(&cert);
            other.profile = profile.into();
            rejected(&g, &defs, i, &other);
        }
        let mut wrong = copy(&cert);
        wrong.base = base(&bad, &Digest([7; 32]));
        wrong.goal = bad.bundle.goal_names[j].digest;
        rejected(&bad, &bad_defs, j, &wrong);
        if id == "router::respond#s12.postcondition.4" {
            no_evidence(&bad, &bad_defs, j);
        }
    }
}

#[test]
fn record_cases_keep_universal_counterexamples_independent() {
    use crate::native_proof::linear4::prepare_records;
    use ukehi::term::{eq, imp, int, not, Bv, Carrier, Term};
    let (g, defs) = generate_02("struct R { x: u8 }
        fn test(r: &R) -> u8 ensures result == r.x { r.x }
        fn main() {}");
    let mut goal = g.obligations.list.iter().find(|o| o.item == "main::test"
        && o.class == Class::Postcondition).unwrap().goal.clone();
    // Each guard is false at exactly one integer, with different witnesses.
    // Reusing the first witness in the second premise would yield 0 = 1.
    let guard = |n: i32| {
        let i = Bv::new("i");
        let body = not(eq(i.var(), int(n)));
        Term::Forall(i, Carrier::Int, Box::new(body))
    };
    let hyp = |term| ukehi::Hyp { term, origin: "guard".into() };
    goal.claim = Term::False;
    goal.hyps = vec![hyp(imp(guard(0), Term::False)), hyp(imp(guard(1), Term::False))];
    assert!(prepare_records(&goal, &defs).is_err());
    // Adding the first universal as a fact does give a contradiction.
    goal.hyps.push(hyp(guard(0)));
    assert_eq!(prepare_records(&goal, &defs).unwrap().claim, Term::True);
}

#[test]
fn record_cases_respect_guard_capacity_and_exhaust_every_branch() {
    use crate::native_proof::linear4::{prepare_records, LIMIT};
    use ukehi::term::{app1, eq, imp, int, le, Bv, Carrier, Term};
    let (_, defs) = generate_02(&format!("struct R {{ x: u8 }}\n{TAGS}"));
    let b = Bv::new("b");
    let i = Bv::new("i");
    let s = Bv::new("s");
    let named = |name: &str| Carrier::Named { module: "main".into(), name: name.into() };
    let binder = |bv, carrier| ukehi::GoalBinder { bv, carrier, source: "case".into() };
    let hyp = |term| ukehi::Hyp { term, origin: "case".into() };
    let mut goal = ukehi::Goal {
        binders: vec![
            binder(Bv::new("r"), named("R")),
            binder(b.clone(), Carrier::Bool),
            binder(i.clone(), Carrier::Int),
            binder(s.clone(), named("Shape")),
        ],
        hyps: vec![hyp(imp(eq(b.var(), Term::BTrue), Term::False))],
        claim: le(int(0), i.var()),
    };
    // A negative i and b = false satisfy the surviving branch.
    assert!(prepare_records(&goal, &defs).is_err());
    goal.hyps.push(hyp(imp(eq(b.var(), Term::BFalse), Term::False)));
    goal.hyps.extend((1..=92).map(|n| hyp(le(int(-n), i.var()))));
    // Two implications, 92 bounds, the negated claim and a guard fill 96 slots.
    assert_eq!(prepare_records(&goal, &defs).unwrap().claim, Term::True);
    goal.hyps.push(hyp(le(int(-93), i.var())));
    assert_eq!(prepare_records(&goal, &defs).unwrap_err(), LIMIT);
    // Shape::Empty has tag 2. The first two impossible arms cannot close this goal.
    goal.hyps = [0, 1].into_iter().map(|n| {
        let tag = app1("MakotoPkg.m_main.tag_Shape", s.var());
        hyp(imp(eq(tag, int(n)), Term::False))
    }).collect();
    assert!(prepare_records(&goal, &defs).is_err());
}

#[test]
fn constructor_equality_replays_the_declared_result_and_rejects_rebinding() {
    let source = r#"
fn test(r: Result<u128, u8>)
    requires is_ok(r) && unwrap_spec(r) == 1250
{
    assert r == Ok(1250);
}
fn main() {}
"#;
    let (g, defs) = generate_02(source);
    let i = target(&g, Class::Assert);
    let cert = accepted_under(&g, &defs, i, CONSTRUCTOR_EQUALITY);
    assert!(cert.prepared);
    malformed(&g, &defs, i, &cert);
    for profile in [PROFILE_4, CLOSED_CONSTRUCTOR, "makoto-linear/4-constructor-equality/2"] {
        let mut wrong = copy(&cert);
        wrong.profile = profile.into();
        rejected(&g, &defs, i, &wrong);
    }
    for rhs in ["Ok(1251)", "Err(7)"] {
        let (bad, bad_defs) = generate_02(&source.replace("Ok(1250)", rhs));
        let j = target(&bad, Class::Assert);
        let mut rebound = copy(&cert);
        rebound.base = base(&bad, &Digest([7; 32]));
        rebound.goal = bad.bundle.goal_names[j].digest;
        rejected(&bad, &bad_defs, j, &rebound);
        no_evidence(&bad, &bad_defs, j);
    }
}

#[test]
fn constructor_equality_needs_the_tag_and_every_active_field() {
    use ukehi::term::{app, app1, eq, int, Bv, Carrier, Term};
    let (mut g, defs) = generate_02(TAGS);
    let s = Bv::new("s");
    let square = Term::Ctor { module: "main".into(), ty: "Shape".into(), variant: "Square".into() };
    let goal = ukehi::Goal {
        binders: vec![ukehi::GoalBinder {
            bv: s.clone(),
            carrier: Carrier::Named { module: "main".into(), name: "Shape".into() },
            source: "s".into(),
        }],
        hyps: [
            ("MakotoPkg.m_main.tag_Shape", 1),
            ("MakotoPkg.m_main.field_Shape_1_0", 4),
            ("MakotoPkg.m_main.field_Shape_1_1", 7),
        ].into_iter().map(|(name, i)| ukehi::Hyp {
            term: eq(app1(name, s.var()), int(i)),
            origin: name.into(),
        }).collect(),
        // Exercise the opposite orientation to the source test.
        claim: eq(app(square.clone(), vec![int(4), int(7)]), s.var()),
    };
    g.obligations.list[0].goal = goal.clone();
    let cert = accepted_under(&g, &defs, 0, CONSTRUCTOR_EQUALITY);
    for i in 0..3 {
        let mut missing = goal.clone();
        missing.hyps.remove(i);
        g.obligations.list[0].goal = missing;
        rejected(&g, &defs, 0, &cert);
        no_evidence(&g, &defs, 0);
    }
    for bad in [
        square.clone(), app(square.clone(), vec![int(4)]),
        app(square.clone(), vec![int(4), Bv::new("s").var()]),
        app(square, vec![int(4), int(7), int(9)]),
        Term::Ctor { module: "other".into(), ty: "Shape".into(), variant: "Empty".into() },
    ] {
        let mut invalid = goal.clone();
        invalid.claim = eq(s.var(), bad);
        assert!(crate::native_proof::linear4::prepare_equality(&invalid, &defs).is_err());
    }
    let mut empty = goal;
    empty.claim = eq(s.var(), Term::Ctor {
        module: "main".into(), ty: "Shape".into(), variant: "Empty".into(),
    });
    let tag = eq(app1("MakotoPkg.m_main.tag_Shape", s.var()), int(2));
    empty.hyps = vec![ukehi::Hyp { term: tag, origin: "tag".into() }];
    g.obligations.list[0].goal = empty.clone();
    let empty_cert = accepted_under(&g, &defs, 0, CONSTRUCTOR_EQUALITY);
    empty.hyps.clear();
    g.obligations.list[0].goal = empty;
    rejected(&g, &defs, 0, &empty_cert);
    no_evidence(&g, &defs, 0);
}

#[test]
fn record_sequences_check_the_original_sort_and_active_indices() {
    use crate::native_proof::linear4::prepare_sequences;
    use ukehi::term::{eq, infix, int, not, Op, Term};
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/0.2/sorted");
    let package = crate::load(&path).unwrap();
    let (mut g, defs) = generated(package.program(), package.rules());
    for id in [
        "sorted::count<key::Key>#d.termination.1",
        "sorted::subrange_len<key::Key>#d.lemma.1",
        "sorted::subrange_at<key::Key>#d.lemma.2",
        "sorted::count_update<key::Key>#s7.assert.1",
        "sorted::count_update<key::Key>#s9.assert.1",
    ] {
        let i = g.obligations.list.iter().position(|o| o.id == id).unwrap();
        let cert = accepted_under(&g, &defs, i, RECORD_SEQUENCES);
        assert!(cert.prepared);
        malformed(&g, &defs, i, &cert);
        let mut wrong = copy(&cert);
        wrong.profile = "makoto-linear/4-record-sequences/2".into();
        rejected(&g, &defs, i, &wrong);
    }

    // An incorrect length remains in the supported fragment but has no proof.
    let i = g.obligations.list.iter().position(|o| o.id == "sorted::subrange_len<key::Key>#d.lemma.1").unwrap();
    let cert = accepted_under(&g, &defs, i, RECORD_SEQUENCES);
    let claim = &mut g.obligations.list[i].goal.claim;
    let Term::Infix(Op::Eq, _, rhs) = claim else { panic!() };
    **rhs = infix(Op::Add, *rhs.clone(), int(1));
    assert!(prepare_sequences(&g.obligations.list[i].goal, &defs).is_ok());
    rejected(&g, &defs, i, &cert);
    no_evidence(&g, &defs, i);

    let i = g.obligations.list.iter().position(|o| o.id == "sorted::subrange_at<key::Key>#d.lemma.2").unwrap();
    let goal = &g.obligations.list[i].goal;
    let Term::Infix(Op::Eq, a, b) = &goal.claim else { panic!() };
    // The integer observation is arbitrary. It cannot be used as an index,
    // projected, ordered or assumed to reflect a particular disequality.
    for claim in [
        not(goal.claim.clone()),
        eq(*a.clone(), int(0)),
        infix(Op::Le, *a.clone(), *b.clone()),
        eq(Term::Proj(a.clone(), "f_major".into()), int(0)),
    ] {
        let mut invalid = goal.clone();
        invalid.claim = claim;
        assert!(prepare_sequences(&invalid, &defs).is_err());
    }
    let mut extra = goal.clone();
    extra.hyps.push(ukehi::Hyp { term: not(goal.claim.clone()), origin: "unusable".into() });
    assert_eq!(prepare_sequences(&extra, &defs).unwrap(), prepare_sequences(goal, &defs).unwrap());

    // Reading s[k + 1] instead of s[k] still has the correct record carrier.
    let cert = accepted_under(&g, &defs, i, RECORD_SEQUENCES);
    let Term::Infix(Op::Eq, _, rhs) = &mut g.obligations.list[i].goal.claim else { panic!() };
    let Term::App(f, args) = rhs.as_mut() else { panic!() };
    assert_eq!(**f, Term::Const("Makoto.Seq.get"));
    args[1] = infix(Op::Add, args[1].clone(), int(1));
    assert!(prepare_sequences(&g.obligations.list[i].goal, &defs).is_ok());
    rejected(&g, &defs, i, &cert);
    no_evidence(&g, &defs, i);
}

#[test]
fn record_specialization_keeps_the_well_formedness_guard() {
    use ukehi::term::{imp, Term};
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/0.2/sorted");
    let package = crate::load(&path).unwrap();
    let (mut g, defs) = generated(package.program(), package.rules());
    let i = g.obligations.list.iter().position(|o| o.id == "sorted::count_at<key::Key>#d.lemma.1").unwrap();
    let cert = accepted(&g, &defs, i);
    assert!(cert.steps.iter().any(|s| matches!(s, derivation::Step::Specialize(..))));
    let hyp = &mut g.obligations.list[i].goal.hyps.last_mut().unwrap().term;
    let Term::Forall(_, _, body) = hyp else { panic!() };
    let Term::Infix(ukehi::term::Op::Imp, _, rhs) = body.as_ref() else { panic!() };
    **body = imp(Term::False, *rhs.clone());
    rejected(&g, &defs, i, &cert);
    no_evidence(&g, &defs, i);
}

#[test]
fn concatenated_records_keep_the_original_order_and_index() {
    use crate::native_proof::linear4::{prepare_record_concat, prepare_sequences};
    let src = r#"
struct Row { value: u8 }
lemma test(xs: Seq<Row>, ys: Seq<Row>, j: int)
    requires 0 <= j && j < ys.len()
    requires j + xs.len() < xs.concat(ys).len()
    ensures xs.concat(ys)[j + xs.len()] == ys[j]
{}
fn main() {}
"#;
    let before = src
        .replace("j < ys.len()", "j < xs.len()")
        .replace("j + xs.len()", "j")
        .replace("== ys[j]", "== xs[j]");
    for (valid, invalid) in [
        (src, src.replace("== ys[j]", "== xs[j]")),
        (before.as_str(), before.replace("== xs[j]", "== ys[j]")),
    ] {
        let (g, defs) = generate_02(valid);
        let i = g.obligations.list.iter().position(|o| o.id == "main::test#d.lemma.1").unwrap();
        let goal = &g.obligations.list[i].goal;
        assert!(prepare_sequences(goal, &defs).is_err());
        assert!(prepare_record_concat(goal, &defs).is_ok());
        let cert = accepted_under(&g, &defs, i, RECORD_CONCAT);
        malformed(&g, &defs, i, &cert);
        let mut changed = copy(&cert);
        changed.profile = RECORD_SEQUENCES.into();
        rejected(&g, &defs, i, &changed);
        let (other, other_defs) = generate_02(&invalid);
        assert_eq!(other.obligations.list[i].id, cert.id);
        let mut rebound = copy(&cert);
        rebound.base = base(&other, &Digest([7; 32]));
        rebound.goal = other.bundle.goal_names[i].digest;
        rejected(&other, &other_defs, i, &rebound);
        no_evidence(&other, &other_defs, i);
    }
}

#[test]
fn vector_slice_nonempty_replays_only_with_its_original_window() {
    let source = r#"
fn take(a: &mut [u8]) requires a.len() > 0 {}
fn test(q: &mut Vec<u8>) requires q.len() == 6 { take(&mut q[2..4]); }
fn main() {}
"#;
    let (mut g, defs) = generate_02(source);
    let i = target(&g, Class::Precondition);
    let cert = accepted_under(&g, &defs, i, VECTOR_SLICE);
    assert!(cert.prepared);
    malformed(&g, &defs, i, &cert);
    for wrong in [PROFILE_4, CONTIGUOUS, "makoto-linear/4-vector-slice/2"] {
        let mut bad = copy(&cert);
        bad.profile = wrong.into();
        rejected(&g, &defs, i, &bad);
    }
    let mut bad_id = copy(&cert);
    bad_id.id.push('x');
    rejected(&g, &defs, i, &bad_id);
    let mut bytes = cert.encode().unwrap();
    bytes.push(b' ');
    assert!(matches!(replay(&defs, &g, cert.base, i, &bytes), Outcome::Open {
        reason: OpenReason::Rejected, ..
    }));

    let (other, other_defs) = generate_02(&source.replace("[2..4]", "[2..2]"));
    let j = target(&other, Class::Precondition);
    assert_eq!(other.obligations.list[j].id, cert.id);
    let mut rebound = copy(&cert);
    rebound.base = base(&other, &Digest([7; 32]));
    rebound.goal = other.bundle.goal_names[j].digest;
    rejected(&other, &other_defs, j, &rebound);
    no_evidence(&other, &other_defs, j);

    // Erase all endpoint facts, even the upper bound supplied by RangeCheck.
    g.obligations.list[i].goal.hyps.clear();
    rejected(&g, &defs, i, &cert);
    no_evidence(&g, &defs, i);
}

#[test]
fn projected_slice_needs_the_exact_outer_field_and_its_unconditional_length() {
    use ukehi::term::{eq, imp, int, seq_len, Carrier, Term};

    let source = r#"
struct Cell { bytes: [u8; 6], flag: u8 }
struct Pair { left: Cell, right: Cell }
fn take(a: &[u8]) requires a.len() > 0 {}
fn test(p: &Pair) { take(&p.left.bytes[2..4]); }
fn main() {}
"#;
    let (mut g, defs) = generate_02(source);
    let i = target(&g, Class::Precondition);
    let cert = accepted_under(&g, &defs, i, FIELD_SLICE);
    assert!(cert.prepared);
    malformed(&g, &defs, i, &cert);
    for wrong in [PROFILE_4, VECTOR_SLICE, "makoto-linear/4-field-slice/2"] {
        let mut bad = copy(&cert);
        bad.profile = wrong.into();
        rejected(&g, &defs, i, &bad);
    }

    let original = g.obligations.list[i].goal.clone();
    let prepare = |goal: &ukehi::Goal| crate::native_proof::linear4::prepare_field_slice(goal, &defs);
    let prepared = prepare(&original).unwrap();
    assert_eq!(prepared.binders.len(), original.binders.len());
    assert!(prepared.hyps.iter().map(|h| &h.term).eq(original.hyps.iter().map(|h| &h.term)));
    for idx in 0..3 {
        let mut duplicate = original.clone();
        duplicate.binders.push(original.binders[idx].clone());
        assert!(prepare(&duplicate).is_err());
        let mut changed = original.clone();
        changed.binders[idx].carrier = Carrier::Bool;
        assert!(prepare(&changed).is_err());
    }
    let field = |side: &str| {
        let root = original.binders[0].bv.var();
        let row = Term::Proj(Box::new(root), side.into());
        Term::Proj(Box::new(row), "f_bytes".into())
    };
    let len = seq_len(field("f_left"));
    let fact = eq(len.clone(), int(6));
    for unusable in [
        eq(seq_len(field("f_right")), int(6)),
        imp(Term::False, fact.clone()),
        eq(len.clone(), int(-1)),
        Term::True,
    ] {
        let mut missing = original.clone();
        missing.hyps[0].term = unusable;
        assert!(prepare(&missing).is_err());
        g.obligations.list[i].goal = missing;
        rejected(&g, &defs, i, &cert);
    }
    g.obligations.list[i].goal = original;
    g.obligations.rules = Rules::V1;
    rejected(&g, &defs, i, &cert);

    let (other, other_defs) = generate_02(&source.replace("[2..4]", "[2..2]"));
    let j = target(&other, Class::Precondition);
    assert_eq!(other.obligations.list[j].id, cert.id);
    let mut rebound = copy(&cert);
    rebound.base = base(&other, &Digest([7; 32]));
    rebound.goal = other.bundle.goal_names[j].digest;
    rejected(&other, &other_defs, j, &rebound);
    no_evidence(&other, &other_defs, j);
}
