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
