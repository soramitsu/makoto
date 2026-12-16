use super::linear4::generate_02;
use super::*;
use crate::native_proof::linear4::prepare_host;
use ukehi::term::{app, eq, int, Bv, Carrier, Term};
use ukehi::{Goal, GoalBinder, Hyp};

// Distinct old contents, distinct input bindings and a nonconstant key.
// The byte values and status code are never fixed by the proof.
const PUBLIC: &str = r#"
fn test(key: [u8; 32], other: [u8; 32]) {
    let alias = key;
    let mut a: [u8; 32] = [10u8; 32];
    let mut b: [u8; 32] = [20u8; 32];
    let r = os_x25519_public(&key, &mut a);
    let s = os_x25519_public(&alias, &mut b);
    if r >= 0 && s >= 0 { assert a == b; }
}
fn main() {}
"#;

fn assertion(g: &Generated) -> usize {
    g.obligations
        .list
        .iter()
        .position(|o| o.class == Class::Assert)
        .unwrap()
}

#[test]
fn x25519_uses_only_the_success_window_and_full_input() {
    let (g, defs) = generate_02(PUBLIC);
    let i = assertion(&g);
    let s = &g.bundle.goal_names[i].statement;
    assert_eq!(
        s.matches("Makoto.V2.Host.os_x25519_public").count(),
        2,
        "{s}"
    );
    assert!(!s.contains("x25519_public_input"));
    let address = base(&g, &Digest([7; 32]));
    let outcome = produce(&defs, &g, address, i);
    let Outcome::Accepted { evidence, .. } = outcome else {
        panic!("{s}\n{outcome:?}")
    };
    let mut cert: Certificate = serde_json::from_slice(&evidence).unwrap();
    assert_eq!(cert.profile, HOST_EQUALITY);
    assert!(cert.prepared);
    assert!(matches!(
        replay(&defs, &g, address, i, &evidence),
        Outcome::Accepted { .. }
    ));
    cert.prepared = false;
    rejected(&g, &defs, i, &cert);
    cert.prepared = true;
    for forged in [
        PROFILE,
        PROFILE_4,
        CONTIGUOUS,
        GUARDED_PUSH,
        CLOSED_CONSTRUCTOR,
    ] {
        cert.profile = forged.into();
        rejected(&g, &defs, i, &cert);
    }
    cert.profile = HOST_EQUALITY.into();
    for changed in [
        PUBLIC.replace("let alias = key", "let alias = other"),
        PUBLIC.replace("r >= 0 && s >= 0", "r >= 0"),
        PUBLIC.replace("r >= 0 && s >= 0", "s >= 0"),
        PUBLIC.replace("r >= 0 && s >= 0", "r < 0 && s < 0"),
        PUBLIC
            .replace("[10u8; 32]", "[10u8; 33]")
            .replace("[20u8; 32]", "[20u8; 33]")
            .replace("mut a: [u8; 32]", "mut a: [u8; 33]")
            .replace("mut b: [u8; 32]", "mut b: [u8; 33]"),
    ] {
        let (bad, ds) = generate_02(&changed);
        let j = assertion(&bad);
        cert.id = bad.obligations.list[j].id.clone();
        cert.base = base(&bad, &Digest([7; 32]));
        cert.goal = bad.bundle.goal_names[j].digest;
        rejected(&bad, &ds, j, &cert);
        assert!(
            matches!(produce(&ds, &bad, cert.base, j), Outcome::Open { .. }),
            "{changed}"
        );
    }
}

#[test]
fn snapshot_congruence_needs_both_inputs_and_the_same_symbol() {
    let (_, defs) = generate_02("fn main() {}");
    let mut g = Goal {
        binders: vec![],
        hyps: vec![],
        claim: Term::False,
    };
    let mut var = |s, carrier| {
        let bv = Bv::new(s);
        let v = bv.var();
        g.binders.push(GoalBinder {
            bv,
            carrier,
            source: String::new(),
        });
        v
    };
    let bytes = Carrier::List(Box::new(Carrier::Int));
    let snap = var("snapshot", bytes.clone());
    let alias = var("alias", bytes.clone());
    let name = var("name", bytes.clone());
    // A fresh binder with the same spelling must not alias the original name.
    let other = var("name", bytes);
    let a = var("first", Carrier::Int);
    let b = var("second", Carrier::Int);
    let lookup = |s, n| app(Term::Const("Makoto.V2.Env.lookup"), vec![s, n]);
    let hyp = |term| Hyp {
        term,
        origin: String::new(),
    };
    g.claim = eq(a.clone(), b.clone());
    g.hyps
        .push(hyp(eq(a.clone(), lookup(snap.clone(), name.clone()))));
    g.hyps
        .push(hyp(eq(b.clone(), lookup(alias.clone(), name.clone()))));
    assert!(prepare_host(&g, &defs).is_err());
    g.hyps.push(hyp(eq(alias.clone(), snap.clone())));
    assert_eq!(prepare_host(&g, &defs).unwrap().claim, Term::True);
    g.hyps[1] = hyp(eq(b.clone(), lookup(alias.clone(), other)));
    assert!(prepare_host(&g, &defs).is_err());
    g.hyps[1] = hyp(eq(
        b.clone(),
        app(Term::Const("other"), vec![alias.clone(), name.clone()]),
    ));
    assert!(prepare_host(&g, &defs).is_err());
    g.hyps[1] = hyp(eq(b.clone(), lookup(alias, name)));
    g.hyps[2] = hyp(ukehi::term::imp(eq(a, int(7)), g.hyps[2].term.clone()));
    assert!(prepare_host(&g, &defs).is_err());
}

#[test]
fn crypto_equalities_check_the_complete_tuple_and_both_success_windows() {
    for (op, width, args, different) in [
        ("x25519_shared", 32, "&key, &data", "&key, &other"),
        ("mlkem768_public", 1184, "&data", "&other"),
        ("mlkem768_decap", 32, "&key, &data", "&key, &other"),
        (
            "bls_sign",
            96,
            "&key, &data, 3, &label, &nonce",
            "&key, &data, 3, &label, &other",
        ),
        (
            "argon2id",
            32,
            "&data, 3, &label, 64, 2, 1",
            "&data, 3, &label, 64, 2, 2",
        ),
        (
            "chacha_seal",
            19,
            "&key, &nonce, &label, 1, &data, 3",
            "&key, &nonce, &label, 2, &data, 3",
        ),
        (
            "chacha_open",
            3,
            "&key, &nonce, &label, 1, &data, 19",
            "&key, &nonce, &label, 1, &other, 19",
        ),
    ] {
        let source = |second: &str, guard: &str, n: usize| {
            format!(
                r#"
fn test(key: &[u8], data: &[u8], label: &[u8], nonce: &[u8], other: &[u8]) {{
    let mut a = [1u8; {n}];
    let mut b = [2u8; {n}];
    let r = os_{op}({args}, &mut a);
    let s = os_{op}({second}, &mut b);
    if {guard} {{ assert a == b; }}
}}
fn main() {{}}
"#
            )
        };
        let both = "r >= 0 && s >= 0";
        let (g, defs) = generate_02(&source(args, both, width));
        let i = assertion(&g);
        let statement = &g.bundle.goal_names[i].statement;
        assert_eq!(
            statement
                .matches(&format!("Makoto.V2.Host.os_{op}"))
                .count(),
            2
        );
        let address = base(&g, &Digest([7; 32]));
        let outcome = produce(&defs, &g, address, i);
        let Outcome::Accepted { evidence, .. } = outcome else {
            panic!("{op}: {outcome:?}\n{statement}")
        };
        let mut cert: Certificate = serde_json::from_slice(&evidence).unwrap();
        assert_eq!(cert.profile, CRYPTO_EQUALITY);
        assert!(cert.prepared);
        assert!(matches!(
            replay(&defs, &g, address, i, &evidence),
            Outcome::Accepted { .. }
        ));
        cert.prepared = false;
        rejected(&g, &defs, i, &cert);
        cert.prepared = true;
        cert.profile = HOST_EQUALITY.into();
        rejected(&g, &defs, i, &cert);
        cert.profile = CRYPTO_EQUALITY.into();
        for changed in [
            source(different, both, width),
            source(args, "r >= 0", width),
            source(args, "s >= 0", width),
            source(args, both, width + 1),
        ] {
            let (bad, ds) = generate_02(&changed);
            let j = assertion(&bad);
            cert.id = bad.obligations.list[j].id.clone();
            cert.base = base(&bad, &Digest([7; 32]));
            cert.goal = bad.bundle.goal_names[j].digest;
            rejected(&bad, &ds, j, &cert);
            assert!(
                matches!(produce(&ds, &bad, cert.base, j), Outcome::Open { .. }),
                "{changed}"
            );
        }
    }
}
