use super::*;
use makoto_front::{check_package, source_map, Options};
use ukehi::{Class, DefinitionBodies};

pub(super) fn generate(source: &str) -> (Generated, DefinitionBodies) {
    let files = [("src/main.mkt", source.as_bytes())];
    let p = check_package(
        &files,
        &Options {
            package: "proofs".into(),
            granted: None,
        },
    )
    .unwrap_or_else(|ds| panic!("{}", ds.render(&source_map(&files))))
    .program;
    let definitions = DefinitionBodies::from_program(&p).unwrap();
    let obligations = ukehi::enumerate(&p).unwrap();
    let bundle = ukehi::emit(&p, &obligations).unwrap();
    let spec_fns = p.spec_fns.iter().map(prove::SpecFnSite::from).collect();
    let generated = Generated {
        closed_tests: None,
        obligations,
        bundle,
        store: Default::default(),
        spec_fns,
    };
    check_definitions(&generated, &definitions).unwrap();
    (generated, definitions)
}

const ARRAY: &str = r#"
spec fn pair(n: int, x: [u8; 2]) -> [u8; 2]
    requires n >= 0
    decreases n
{
    if n == 0 { x } else { pair(n - 1, x) }
}
fn test(n: u8, x: [u8; 2]) {
    assert forall |i in 0..2| 0 <= pair(n as int, x)[i] <= 255;
}
fn main() {}
"#;

const FINITE: &str = r#"
spec fn count(n: int, limit: int) -> bool
    requires n >= 0
    decreases n
{
    if n == 0 { true } else { n <= limit && count(n - 1, limit) }
}
fn test(n: u8)
    requires count(2, n as int)
    requires n >= 3
{
    assert count(3, n as int);
}
fn main() {}
"#;

const DISCRETE: &str = r#"
spec fn width(n: int) -> bool { n == 1 || n == 2 || n == 4 }
fn test(a: &[u8], n: usize)
    requires width(n as int)
    requires n <= a.len()
    requires forall |i in 0..n| a[i] == 3
{
    assert n <= 4 && (forall |j in 0..n| a[j] == 3);
}
fn main() {}
"#;

// Select the rule explicitly. A cheaper proof found first by the portfolio
// would otherwise hide regressions in decomposition or in replay of its leaves.
pub(super) fn certificate(
    g: &Generated,
    defs: &DefinitionBodies,
    i: usize,
    rule: Translation,
) -> Certificate {
    let obligation = &g.obligations.list[i];
    let mut cert = Certificate {
        profile: PROFILE.into(),
        base: base(g, &Digest([7; 32])),
        id: obligation.id.clone(),
        goal: g.bundle.goal_names[i].digest,
        translation: rule,
        components: vec![],
        cuts: vec![],
        steps: vec![],
        prepared: false,
        weights: vec![],
    };
    if matches!(
        rule,
        Translation::Induction
            | Translation::DiscreteRanges
            | Translation::DiscreteCases
            | Translation::Cases
            | Translation::CaseComponents
            | Translation::Control
            | Translation::InvertedCases
    ) {
        let goals = component_goals(rule, &obligation.goal, defs).unwrap();

        for goal in goals {
            let (choice, weights) = [
                Translation::Direct,
                Translation::Bounds,
                Translation::Congruence,
                Translation::Focused,
            ]
            .into_iter()
            .find_map(|r| witness(r, defs, &goal).ok().map(|w| (r, w)))
            .expect("each case needs its own proof");
            cert.components.push(choice);
            cert.weights.extend(weights);
        }
    } else {
        cert.weights = witness(rule, defs, &obligation.goal).unwrap();
    }
    cert
}

fn rejected(g: &Generated, defs: &DefinitionBodies, i: usize, cert: &Certificate) {
    let outcome = replay(defs, g, cert.base, i, &cert.encode().unwrap());
    assert!(
        matches!(
            outcome,
            Outcome::Open {
                reason: OpenReason::Rejected,
                ..
            }
        ),
        "{outcome:?}"
    );
}

fn exercise(source: &str, changed: &str, class: Class, rule: Translation) {
    let (g, defs) = generate(source);
    let cases = g
        .obligations
        .list
        .iter()
        .enumerate()
        .filter(|(_, o)| o.item == "main::test" && o.class == class)
        .collect::<Vec<_>>();
    let [(i, obligation)] = cases.as_slice() else {
        panic!("expected a single target obligation: {cases:?}")
    };
    let i = *i;
    let id = &obligation.id;
    let mut cert = certificate(&g, &defs, i, rule);
    let bytes = cert.encode().unwrap();
    let accepted = replay(&defs, &g, cert.base, i, &bytes);
    assert!(
        matches!(&accepted,Outcome::Accepted{evidence,..} if evidence==&bytes),
        "{accepted:?}"
    );

    if let Some(last) = cert.components.pop() {
        rejected(&g, &defs, i, &cert);
        cert.components.push(last);
    }
    let last = cert.weights.pop().expect("nontrivial proof");
    rejected(&g, &defs, i, &cert);
    cert.weights.push(last);

    // Rebind every identity so rejection must come from regenerating the proof
    // for the changed proposition or definition, even when the statement is unchanged.
    let (other, other_defs) = generate(changed);
    let j = other.obligations.get(id).unwrap().0 - 1;
    let new_base = base(&other, &Digest([7; 32]));
    assert_ne!(cert.base, new_base);
    cert.base = new_base;
    cert.goal = other.bundle.goal_names[j].digest;
    rejected(&other, &other_defs, j, &cert);
    // The counterexample must also stay open when the producer can change rules.
    let result = produce(&other_defs, &other, new_base, j);
    assert!(
        matches!(
            result,
            Outcome::Open {
                reason: OpenReason::NoEvidence,
                ..
            }
        ),
        "{result:?}"
    );
}

#[test]
fn predicate_equation_retains_its_own_bound_index() {
    let source = r#"
spec fn bounded(k: int) -> bool {
    forall |i in 0..k| i + 1 <= k
}
fn test(k: usize) { assert bounded(k as int); }
fn main() {}
"#;
    // For k = 1, the edited statement fails at i = 0. Keep the exact same
    // call in the goal and rebind the evidence to the changed definition.
    exercise(
        source,
        &source.replace("i + 1", "i + 2"),
        Class::Assert,
        Translation::Recursive,
    );
}

#[test]
fn induction_preserves_every_byte_including_the_maximum() {
    exercise(
        ARRAY,
        &ARRAY.replace("<= 255", "<= 254"),
        Class::Assert,
        Translation::Induction,
    );
}

#[test]
fn finite_unfolding_requires_the_last_step() {
    // The previous two calls still hold for n=2.
    exercise(
        FINITE,
        &FINITE.replace("n >= 3", "n >= 2"),
        Class::Assert,
        Translation::Recursive,
    );
}

#[test]
fn enumerated_width_cases_recheck_the_domain_and_each_element() {
    exercise(
        DISCRETE,
        &DISCRETE.replace("n == 4", "n == 5"),
        Class::Assert,
        Translation::DiscreteCases,
    );
    exercise(
        DISCRETE,
        &DISCRETE.replace("a[j] == 3", "a[j] == 4"),
        Class::Assert,
        Translation::DiscreteRanges,
    );
}

const UPDATE: &str = r#"
fn test(a: &mut [u8], n: usize) -> Option<usize>
    requires n < a.len()
    ensures match result {
        Some(k) => k < a.len() && a[k] == 42 && a.len() == old(a).len(),
        None => a == old(a),
    }
{ a[n] = 42; Some(n) }
fn main() {}
"#;

const TRIANGULAR: &str = r#"
spec fn triangular(n: int) -> int
    requires n >= 0
    decreases n
{ if n == 0 { 0 } else { n + triangular(n - 1) } }
fn test(n: u8) {
    assert triangular(n as int + 1) == n as int + 1 + triangular(n as int);
}
fn main() {}
"#;

#[test]
fn returned_index_names_the_updated_byte() {
    exercise(
        UPDATE,
        &UPDATE.replace("a[n] = 42", "a[n] = 43"),
        Class::Postcondition,
        Translation::FrameReturn,
    );
}

#[test]
fn one_recursive_equation_proves_the_successor_but_not_an_off_by_one_step() {
    for rule in [Translation::Recursive, Translation::RecursiveCore] {
        exercise(
            TRIANGULAR,
            &TRIANGULAR.replace("== n as int + 1", "== n as int + 2"),
            Class::Assert,
            rule,
        );
    }
}

const JOIN: &str = r#"
fn test(x: Option<u8>, a: &mut [u8]) -> Option<u8>
    requires a.len() > 1
    ensures match result {
        Some(n) => a.len() >= 2 && a[1] == old(a)[1],
        None => a.len() >= 2 && a[0] == 42,
    }
{
    a[0] = 42;
    match x {
        Some(v) => Some(v),
        None => None,
    }
}
fn main() {}
"#;

#[test]
fn joined_option_checks_both_mutable_buffer_postconditions() {
    for wrong in [
        JOIN.replace("a[1] == old(a)[1]", "a[0] == old(a)[0]"),
        JOIN.replace("a[0] == 42", "a[0] == 41"),
    ] {
        exercise(JOIN, &wrong, Class::Postcondition, Translation::FrameReturn);
    }
}

const INVERT: &str = r#"
spec fn selected(b: bool, n: int) -> int { if b { n } else { 0 } }
fn test(b: bool, n: u8)
    requires selected(b, n as int) > 0
{
    assert b && n >= 1;
}
fn main() {}
"#;

#[test]
fn inversion_cannot_discard_a_feasible_default() {
    exercise(
        INVERT,
        &INVERT.replace("> 0", ">= 0"),
        Class::Assert,
        Translation::InvertedCases,
    );
}

const RECORD: &str = r#"
#[derive(Copy)]
struct Pair { lo: u8, hi: u8 }
#[derive(Copy)]
struct Header { pair: Pair, tag: u8 }
fn test(h: Option<Header>)
    requires match h {
        Some(x) => x.pair.lo == 4 && x.tag == 8 && x.pair.hi == 7,
        None => false,
    }
{
    assert match h {
        Some(x) => x.pair.lo as int + x.pair.hi as int + x.tag as int == 19,
        None => false,
    };
}
fn main() {}
"#;

#[test]
fn assembling_nested_fields_requires_the_option_to_be_present() {
    exercise(
        RECORD,
        &RECORD.replacen("None => false", "None => true", 1),
        Class::Assert,
        Translation::ConcreteEncodings,
    );
}

const BUFFER: &str = r#"
spec fn total(s: Seq<u8>, n: int) -> int
    requires 0 <= n <= s.len()
    decreases n
{ if n == 0 { 0 } else { s[n - 1] as int + total(s, n - 1) } }
fn test(a: &[u8])
    requires a.len() == 4
    requires forall |i in 0..4| a[i] == i + 1
{
    assert total(a, 4) == 10;
}
fn main() {}
"#;

#[test]
fn concrete_recursion_needs_the_last_cell() {
    exercise(
        BUFFER,
        &BUFFER.replace("0..4", "0..3"),
        Class::Assert,
        Translation::Grounded,
    );
}

mod big_integers;
mod cache_poison;
mod closed_store;
mod fold_step;
mod frames;
mod host_equality;
mod linear4;
mod map_cancel;
mod map_updates;
mod paths;
mod record_paths;
pub(super) mod semantics;
mod structural;
mod structural_wf;
mod tree;
