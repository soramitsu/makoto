//! Byte-exact conformance with the Lean blocks of appendix A1 (§7, §9, §10).

mod common;

use common::*;
use makoto_core::{Rvalue, Ty};
use makoto_validate::build::*;
use ukehi::*;

fn bundle(p: &makoto_core::Program) -> (Obligations, LeanBundle) {
    let obs = enumerate(p).unwrap_or_else(|d| panic!("{d:#?}"));
    let b = emit(p, &obs).unwrap_or_else(|d| panic!("{d:#?}"));
    (obs, b)
}

/// Extract `def G<n> : Prop := …` from a Goals module.
fn goal_def(goals: &str, n: usize) -> String {
    let head = format!("def G{n} : Prop :=\n");
    let start = goals.find(&head).expect("goal present");
    let rest = &goals[start..];
    let end = rest.find("\n\n").map(|e| e + 1).unwrap_or(rest.len());
    rest[..end].to_string()
}

const A1_G2: &str = "def G2 : Prop :=
  ∀ (x0_a : List Int) (x0_i : Int) (t0_0 : Int) (t1_0 : Bool),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_a)) ∧ (((Makoto.Seq.len x0_a) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_a)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (4294967295 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_i) ∧ (x0_i ≤ (18446744073709551615 : Int))) →
    (h3 : t0_0 = (Makoto.Seq.len x0_a)) →
    (h4 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →
    (h5 : t1_0 = (decide (x0_i < t0_0))) →
    (h6 : t1_0 = true) →
    x0_i < (Makoto.Seq.len x0_a)
";

const A1_G3: &str = "def G3 : Prop :=
  ∀ (x0_a : List Int) (x0_i : Int) (t0_0 : Int) (t1_0 : Bool) (t2_0 : Int) (t3_0 : Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_a)) ∧ (((Makoto.Seq.len x0_a) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_a)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (4294967295 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_i) ∧ (x0_i ≤ (18446744073709551615 : Int))) →
    (h3 : t0_0 = (Makoto.Seq.len x0_a)) →
    (h4 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →
    (h5 : t1_0 = (decide (x0_i < t0_0))) →
    (h6 : t1_0 = true) →
    (h7 : t2_0 = x0_i) →
    (h8 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (18446744073709551615 : Int))) →
    (h9 : t2_0 < (Makoto.Seq.len x0_a)) →
    (h10 : t3_0 = (Makoto.Seq.get x0_a t2_0)) →
    (h11 : ((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (4294967295 : Int))) →
    (x0_i < (Makoto.Seq.len x0_a)) → (t3_0 = (Makoto.Seq.get x0_a x0_i))
";

#[test]
fn worked_example_goals_are_byte_exact() {
    let (obs, b) = bundle(&get_or_zero());
    let ids: Vec<&str> = obs.list.iter().map(|o| o.id.as_str()).collect();
    assert_eq!(
        ids,
        [
            "main::get_or_zero#d.spec_wf.1",
            "main::get_or_zero#s3.bounds.1",
            "main::get_or_zero#s5.postcondition.1",
            "main::get_or_zero#s6.postcondition.1",
        ]
    );
    assert_eq!(goal_def(&b.goals, 2), A1_G2);
    assert_eq!(goal_def(&b.goals, 3), A1_G3);
    // G1: `a[i]` in the ensures clause is in range under `i < a.len()`.
    let g1 = &b.goal_names[0];
    assert!(g1.statement.starts_with("∀ (x0_a : List Int) (x0_i : Int) (r0 : Int),\n"), "{}", g1.statement);
    assert!(g1.statement.ends_with("\n  ((0 : Int) ≤ x0_i) ∧ (x0_i < (Makoto.Seq.len x0_a))"), "{}", g1.statement);
    assert!(g1.statement.contains("(h4 : x0_i < (Makoto.Seq.len x0_a)) →"), "{}", g1.statement);
}

#[test]
fn module_framing_is_fixed() {
    let (_, b) = bundle(&get_or_zero());
    assert_eq!(b.defs, "import Makoto.Prelude\nimport Makoto.Proof.Termination\n\nnamespace MakotoPkg\nnoncomputable section\n\nend\nend MakotoPkg\n");
    assert!(b.goals.starts_with("import MakotoPkg.Defs\n\nnamespace MakotoPkg.Goals\n\ndef G1 : Prop :=\n"));
    assert!(b.goals.ends_with(")\n\nend MakotoPkg.Goals\n"));
    assert_eq!(b.goals.matches("\n\ndef G").count(), 4);
}

const A1_SUM: &str = "def m_ledger.sf_sum (x0_s : List Int) : Int :=
  @dite Int (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_s)) → (((0 : Int) ≤ (Makoto.Seq.get x0_s w0)) ∧ ((Makoto.Seq.get x0_s w0) ≤ (18446744073709551615 : Int))))) (Classical.propDecidable _) (fun g0 => if c1 : (Makoto.Seq.len x0_s) = (0 : Int) then (0 : Int) else ((MakotoPkg.m_ledger.sf_sum (Makoto.Seq.subrange x0_s (0 : Int) ((Makoto.Seq.len x0_s) - (1 : Int)))) + (Makoto.Seq.get x0_s ((Makoto.Seq.len x0_s) - (1 : Int))))) (fun g0 => (0 : Int))
termination_by ((Makoto.Seq.len x0_s) + (1 : Int)).toNat
decreasing_by makoto_decreasing
";

const A1_SORTED: &str = "def m_search.sf_sorted (x0_a : List Int) : Prop :=
  ∀ b0_i : Int, ∀ b1_j : Int, (((0 : Int) ≤ b0_i) ∧ ((b0_i ≤ b1_j) ∧ (b1_j < (Makoto.Seq.len x0_a)))) → ((Makoto.Seq.get x0_a b0_i) ≤ (Makoto.Seq.get x0_a b1_j))
";

#[test]
fn spec_function_definitions_are_byte_exact() {
    let (_, b) = bundle(&ledger_sum());
    assert_eq!(
        b.defs,
        format!("import Makoto.Prelude\nimport Makoto.Proof.Termination\n\nnamespace MakotoPkg\nnoncomputable section\n\n{A1_SUM}\nend\nend MakotoPkg\n")
    );
    let (_, b) = bundle(&search_sorted());
    assert!(b.defs.contains(&format!("\n\n{A1_SORTED}\n")), "{}", b.defs);
}

#[test]
fn equal_statements_at_different_sites() {
    let (obs, b) = bundle(&assert_pair());
    let f = b.goal("main::f#s0.assert.1").expect("f's assertion");
    let g = b.goal("main::g#s1.assert.1").expect("g's assertion");
    assert_eq!(f.statement.as_bytes(), [0x54, 0x72, 0x75, 0x65]);
    assert_eq!(g.statement.as_bytes(), [0x54, 0x72, 0x75, 0x65]);
    assert_eq!(f.digest, g.digest);
    assert_ne!(f.id, g.id);
    let ids: Vec<&str> = obs.list.iter().map(|o| o.id.as_str()).collect();
    assert_eq!(ids, ["main::f#s0.assert.1", "main::g#s1.assert.1"]);
    let pairs = b.goal_digests();
    assert_eq!(pairs.len(), 2);
    // The digest binds rules, prelude, definitions and statement (A1 §9).
    assert_eq!(f.digest, goal_digest(&b.prelude_digest, &b.definitions_digest, "True"));
    assert_ne!(f.digest, goal_digest(&prelude_digest_of(b"x"), &b.definitions_digest, "True"));
}

#[test]
fn unused_recursive_binding_is_kept_in_the_definition() {
    let (_, b) = bundle(&unused_recursive_let());
    assert!(
        b.defs.contains("let b0_unused : Int := MakotoPkg.m_main.sf_f x0_n; MakotoPkg.m_main.sf_f (x0_n - (1 : Int))"),
        "{}",
        b.defs
    );
}

#[test]
fn recursive_spec_functions_owe_termination_goals() {
    let (obs, b) = bundle(&wildcard_match_self_call());
    let ids: Vec<&str> = obs.list.iter().map(|o| o.id.as_str()).collect();
    assert_eq!(ids, ["main::f#d.termination.1", "main::f#d.termination.2"]);
    // f(n) under `¬(n ≤ 0)`: the open goal `n < n`.
    assert_eq!(
        b.goal_names[0].statement,
        "∀ (x0_n : Int),\n  (h1 : ¬(x0_n ≤ (0 : Int))) →\n  ((0 : Int) ≤ x0_n) ∧ (x0_n < x0_n)"
    );
    // f(n - 1) inside the wildcard arm: the arm's tag test is `True`.
    assert_eq!(
        b.goal_names[1].statement,
        "∀ (x0_n : Int),\n  (h1 : ¬(x0_n ≤ (0 : Int))) →\n  (h2 : True) →\n  ((0 : Int) ≤ x0_n) ∧ ((x0_n - (1 : Int)) < x0_n)"
    );
    // The scrutinee is bound once in a typed `let` before the arm is selected.
    assert!(
        b.defs.contains("(let m0 : Int := MakotoPkg.m_main.sf_f x0_n; MakotoPkg.m_main.sf_f (x0_n - (1 : Int)))"),
        "{}",
        b.defs
    );
}

#[test]
fn recursive_quantifiers_and_short_circuits_keep_their_guards() {
    let (obs, b) = bundle(&guarded_recursion());
    assert!(
        b.defs.contains("if c1 : x0_n > (0 : Int) then (let m0 : Int := (0 : Int); let m1 : Int := x0_n; ∃ b0_i : Int, if c2 : (m0 ≤ b0_i) ∧ (b0_i < m1) then (MakotoPkg.m_main.sf_g b0_i) else False) else False"),
        "{}",
        b.defs
    );
    let t: Vec<&Obligation> = obs.list.iter().filter(|o| o.class == Class::Termination).collect();
    assert_eq!(t.len(), 1);
    let g = b.goal(&t[0].id).unwrap();
    assert_eq!(
        g.statement,
        "∀ (x0_n : Int) (b0_i : Int),\n    (h1 : (0 : Int) ≤ x0_n) →\n    (h2 : x0_n > (0 : Int)) →\n    (h3 : ((0 : Int) ≤ b0_i) ∧ (b0_i < x0_n)) →\n    ((0 : Int) ≤ x0_n) ∧ (b0_i < x0_n)"
            .replace("\n    ", "\n  ")
    );
}

#[test]
fn instantiated_contracts_do_not_capture() {
    let (obs, b) = bundle(&cross_item_capture());
    let pre = obs.list.iter().find(|o| o.class == Class::Precondition).unwrap();
    assert_eq!(pre.id, "main::op#s1.precondition.1");
    // The caller's `b0_i` is the argument; the callee's binder is renamed `z0`.
    assert_eq!(b.goal(&pre.id).unwrap().statement, "∀ (b0_i : Int),\n  ∀ z0 : Int, b0_i = z0");
    // The `assert forall` in a parameterless function has its opened binder on the `∀` line.
    let a = b.goal("main::op#s0.assert.1").unwrap();
    assert_eq!(a.statement, "∀ (b0_i : Int),\n  True");
}

#[test]
fn ensures_definedness_assumes_preserved_slice_length() {
    let (obs, b) = bundle(&keep_slice());
    let ids: Vec<&str> = obs.list.iter().map(|o| o.id.as_str()).collect();
    assert_eq!(ids, ["main::keep#d.spec_wf.1", "main::keep#d.spec_wf.2", "main::keep#s0.postcondition.1"]);
    // `old(a)[i]`: under the range of `i` over the final length and the length equation.
    assert_eq!(
        b.goal_names[1].statement,
        "∀ (x0_a : List Int) (x1_a : List Int) (b0_i : Int),\n  \
         (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_a)) ∧ (((Makoto.Seq.len x0_a) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_a)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (255 : Int))))))) →\n  \
         (h2 : ((0 : Int) ≤ (Makoto.Seq.len x1_a)) ∧ (((Makoto.Seq.len x1_a) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x1_a)) → (((0 : Int) ≤ (Makoto.Seq.get x1_a w0)) ∧ ((Makoto.Seq.get x1_a w0) ≤ (255 : Int))))))) →\n  \
         (h3 : (Makoto.Seq.len x1_a) = (Makoto.Seq.len x0_a)) →\n  \
         (h4 : ((0 : Int) ≤ b0_i) ∧ (b0_i < (Makoto.Seq.len x1_a))) →\n  \
         ((0 : Int) ≤ b0_i) ∧ (b0_i < (Makoto.Seq.len x0_a))"
    );
    // Arrays get no equation: their length is in their `wf`.
    let (_, b) = bundle(&makoto_validate::samples::aggregates());
    assert!(!b.goals.contains("keeps"));
}

#[test]
fn loop_cut_keeps_slice_length() {
    let (_, b) = bundle(&touch_slice());
    // At the cut: the fresh versions' `wf` (in `LocalId` order), then the length equation of
    // each slice-typed one, then the invariants.
    let g = b.goal("main::touch#s1.spec_wf.4").unwrap();
    let lines: Vec<&str> = g.statement.lines().collect();
    assert!(lines[4].starts_with("  (h4 : ((0 : Int) ≤ (Makoto.Seq.len x1_a))"), "{}", g.statement);
    assert!(lines[5].starts_with("  (h5 : ((0 : Int) ≤ x1_i)"), "{}", g.statement);
    assert_eq!(lines[6], "  (h6 : (Makoto.Seq.len x1_a) = (Makoto.Seq.len x0_a)) →");
    assert_eq!(lines[7], "  (h7 : x1_i ≤ (Makoto.Seq.len x1_a)) →");
    // Arrays get none: their length is in their `wf`.
    let p = one_fn(&[], Ty::Unit, |f, _| {
        let a = f.local_mut("a", Ty::Array(Box::new(int(U8)), 2));
        let c = f.temp(int(USIZE));
        vec![
            let_(a, Rvalue::Array(vec![cint(0, U8), cint(0, U8)])),
            while_(vec![], cbool(false), vec![], vec![s_int(0)], vec![bounds_check(c, cint(0, USIZE), pl(a)), assign(pl_index(pl(a), c), cint(1, U8))]),
            ret_unit(),
        ]
    });
    let (_, b) = bundle(&p);
    assert!(!b.goals.contains("(Makoto.Seq.len x1_a) = (Makoto.Seq.len x0_a)"), "{}", b.goals);
}
