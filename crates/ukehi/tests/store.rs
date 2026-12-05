//! Proof-script files (appendix A2 §7), default scripts and the elaboration wrapper
//! (appendix A1 §8.7).

mod common;

use makoto_base::Digest;
use ukehi::*;

fn bundle() -> (makoto_core::Program, Obligations, LeanBundle) {
    let p = common::get_or_zero();
    let obs = enumerate(&p).unwrap();
    let b = emit(&p, &obs).unwrap();
    (p, obs, b)
}

#[test]
fn parse_normalize_and_digest() {
    let (_, obs, b) = bundle();
    let d2 = b.goal("main::get_or_zero#s3.bounds.1").unwrap().digest;
    let text = format!(
        "-- proofs for get_or_zero\r\n\r\n-- @goal main::get_or_zero#s3.bounds.1 {d2}\r\nintros\r\nomega\r\n  \r\n\t\r\n\r\n-- @goal main::get_or_zero#d.spec_wf.1 {}\nexact trivial\n",
        Digest([0; 32])
    );
    let f = parse_proof_file("proofs/main/get_or_zero.proof", &text).unwrap();
    assert_eq!((f.module.as_str(), f.item.as_str()), ("main", "get_or_zero"));
    assert_eq!(f.entries.len(), 2);
    assert_eq!(f.entries[0].script, "intros\nomega");
    assert_eq!(f.entries[0].line, 3);
    assert_eq!(f.entries[0].script_digest, script_digest("intros\nomega"));
    assert_eq!(f.entries[1].script, "exact trivial");
    let store = ProofStore::new(vec![f], &obs).unwrap();
    assert_eq!(store.lookup("main::get_or_zero#s3.bounds.1").unwrap().script, "intros\nomega");
    assert_eq!(store.state("main::get_or_zero#s3.bounds.1", &b), Some(ScriptState::Current));
    let stale = store.stale(&b);
    assert_eq!(stale.len(), 1);
    assert_eq!(stale[0].0, "main::get_or_zero#d.spec_wf.1");
    assert!(store.lookup("main::get_or_zero#s5.postcondition.1").is_none());
}

#[test]
fn normalization_rules() {
    assert_eq!(normalize_script("a\r\nb\r\n"), "a\nb");
    assert_eq!(normalize_script("a\n \t\n\n"), "a");
    assert_eq!(normalize_script("  a\n\n  b\n"), "  a\n\n  b");
    assert_eq!(normalize_script(""), "");
}

#[test]
fn malformed_files_are_rejected() {
    let d = Digest([0; 32]);
    let err = |path: &str, text: &str| parse_proof_file(path, text).unwrap_err()[0].code.clone();
    assert_eq!(err("proofs/main/x.proof", "intros\n"), "U0102");
    assert_eq!(err("proofs/main/x.proof", "-- @goal main::x#s0.bounds.1\n"), "U0101");
    assert_eq!(err("proofs/main/x.proof", &format!("-- @goal main::x#s0.bounds.1  {d}\n")), "U0101");
    assert_eq!(err("proofs/main/x.proof", &format!("-- @goal  main::x#s0.bounds.1 {d}\n")), "U0101");
    assert_eq!(err("proofs/main/x.proof", &format!("-- @goal main::x#s0.bogus.1 {d}\n")), "U0101");
    assert_eq!(err("proofs/main/x.proof", &format!("-- @goal main::x#s0.bounds.0 {d}\n")), "U0101");
    assert_eq!(err("proofs/main/x.proof", &format!("-- @goal main::x#s0.bounds.1 {}\n", d.to_string().to_uppercase())), "U0101");
    assert_eq!(err("proofs/main/x.proof", &format!("-- @goal main::x#s0.bounds.1 {d}\nx\n-- @goalx\n")), "U0101");
    assert_eq!(err("proofs/x.proof", ""), "U0106");
    assert_eq!(err("proofs/main/x.lean", ""), "U0106");
    assert_eq!(err("proofs/main/../x.proof", ""), "U0106");
    // Comments and blank lines are fine before the first header; an example item is a file.
    assert!(parse_proof_file("proofs/main/@example2.proof", "-- c\n\n").is_ok());
}

#[test]
fn duplicates_orphans_and_wrong_items() {
    let (_, obs, _) = bundle();
    let d = Digest([7; 32]);
    let file = |path: &str, ids: &[&str]| {
        let text: String = ids.iter().map(|id| format!("-- @goal {id} {d}\nomega\n")).collect();
        parse_proof_file(path, &text).unwrap()
    };
    let codes = |files: Vec<ProofFile>| -> Vec<String> { ProofStore::new(files, &obs).unwrap_err().into_iter().map(|e| e.code).collect() };
    assert_eq!(
        codes(vec![file("proofs/main/get_or_zero.proof", &["main::get_or_zero#s3.bounds.1", "main::get_or_zero#s3.bounds.1"])]),
        ["U0103"]
    );
    assert_eq!(
        codes(vec![
            file("proofs/main/get_or_zero.proof", &["main::get_or_zero#s3.bounds.1"]),
            file("proofs/main/main.proof", &["main::get_or_zero#s3.bounds.1"]),
        ]),
        ["U0103"]
    );
    assert_eq!(codes(vec![file("proofs/main/get_or_zero.proof", &["main::get_or_zero#s9.bounds.1"])]), ["U0104"]);
    assert_eq!(codes(vec![file("proofs/main/main.proof", &["main::get_or_zero#s3.bounds.1"])]), ["U0105"]);
}

#[test]
fn writer_and_digest_rewrite() {
    let (_, obs, b) = bundle();
    let g = b.goal("main::get_or_zero#s3.bounds.1").unwrap();
    let text = write_proof_file(&[
        (g.id.clone(), Digest([1; 32]), "intros\nomega\n\n".into()),
        ("main::get_or_zero#d.spec_wf.1".into(), Digest([2; 32]), "exact trivial".into()),
    ]);
    assert_eq!(
        text,
        format!("-- @goal {} {}\nintros\nomega\n\n-- @goal main::get_or_zero#d.spec_wf.1 {}\nexact trivial\n", g.id, Digest([1; 32]), Digest([2; 32]))
    );
    let f = parse_proof_file("proofs/main/get_or_zero.proof", &text).unwrap();
    let store = ProofStore::new(vec![f], &obs).unwrap();
    assert!(matches!(store.state(&g.id, &b), Some(ScriptState::Stale { .. })));
    let fixed = rewrite_digest(&text, &g.id, &g.digest).unwrap();
    assert_eq!(fixed.len(), text.len());
    let f = parse_proof_file("proofs/main/get_or_zero.proof", &fixed).unwrap();
    let store = ProofStore::new(vec![f], &obs).unwrap();
    assert_eq!(store.state(&g.id, &b), Some(ScriptState::Current));
    // Only the header changed; the scripts' bytes are untouched.
    assert_eq!(store.lookup(&g.id).unwrap().script, "intros\nomega");
    assert!(rewrite_digest(&text, "main::get_or_zero#s5.postcondition.1", &g.digest).is_none());
}

#[test]
fn ids_parse() {
    assert_eq!(
        parse_id("main::f#s12.overflow.3"),
        Some(("main".into(), "f".into(), Some(12), Class::Overflow, 3))
    );
    assert_eq!(parse_id("main::@example2#d.example.1"), Some(("main".into(), "@example2".into(), None, Class::Example, 1)));
    for bad in ["main::f#s.overflow.1", "main::f#s01.overflow.1", "main::f#x1.overflow.1", "f#s1.overflow.1", "main::f#s1.overflow", "main::f-g#s1.bounds.1"] {
        assert!(parse_id(bad).is_none(), "{bad}");
    }
}

#[test]
fn default_scripts_and_wrapper() {
    use makoto_core::{Hint, SpecFnId};
    let p = makoto_validate::samples::binary_search();
    let obs = enumerate(&p).unwrap();
    let mut o = obs.list[0].clone();
    assert_eq!(default_script(&p, &o), "ukehi_auto");
    for (h, s) in [(Hint::Auto, "ukehi_auto"), (Hint::Arith, "ukehi_arith"), (Hint::Bits, "ukehi_bits"), (Hint::Compute, "ukehi_compute")] {
        o.hint = Some(h);
        assert_eq!(default_script(&p, &o), s);
    }
    o.hint = Some(Hint::Unfold(vec![SpecFnId(0)]));
    assert_eq!(default_script(&p, &o), "ukehi_unfold [MakotoPkg.m_main.sf_sorted]");
    assert_eq!(
        wrapper(7, "intro h\n\nomega\n"),
        "import Makoto.Proof.Auto\nimport MakotoPkg.Defs\nimport MakotoPkg.Goals\ntheorem MakotoEvidence.ev : MakotoPkg.Goals.G7 := by\n  unfold MakotoPkg.Goals.G7\n  intro h\n\n  omega\n"
    );
    // An `assert` carries its hint.
    let t = obs.list.iter().find(|o| o.class == Class::Assert).unwrap();
    assert_eq!(t.hint, Some(Hint::Auto));
}
