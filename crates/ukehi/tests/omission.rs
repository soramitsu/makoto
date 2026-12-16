//! Omission tests: for each statement and operation kind, a program containing exactly one
//! instance, with the exact list of obligation ids (and so classes and ordinals) produced.

mod common;

use common::*;
use makoto_core::*;
use makoto_validate::build::*;
use makoto_validate::samples;
use ukehi::*;

/// The ids of an item's obligations, without the item prefix.
fn ids(p: &Program, item: &str) -> Vec<String> {
    let obs = enumerate(p).unwrap_or_else(|d| panic!("{d:#?}"));
    // Every program is also emitted, so the Lean text exists for every shape tested here.
    emit(p, &obs).unwrap_or_else(|d| panic!("{d:#?}"));
    obs.list
        .iter()
        .filter(|o| o.item == item)
        .map(|o| o.id.strip_prefix(item).unwrap().to_string())
        .collect()
}

fn op_ids(p: &Program) -> Vec<String> {
    ids(p, "main::op")
}

#[test]
fn binary_operations() {
    let cases: &[(BinOp, &[&str])] = &[
        (BinOp::Add, &["#s0.overflow.1"]),
        (BinOp::Sub, &["#s0.overflow.1"]),
        (BinOp::Mul, &["#s0.overflow.1"]),
        (BinOp::AddWrap, &[]),
        (BinOp::SubWrap, &[]),
        (BinOp::MulWrap, &[]),
        (BinOp::Div, &["#s0.div_zero.1"]),
        (BinOp::Rem, &["#s0.div_zero.1"]),
        (BinOp::Shl, &["#s0.shift.1", "#s0.overflow.1"]),
        (BinOp::ShlWrap, &["#s0.shift.1"]),
        (BinOp::Shr, &["#s0.shift.1"]),
        (BinOp::BitAnd, &[]),
        (BinOp::BitOr, &[]),
        (BinOp::BitXor, &[]),
        (BinOp::Eq, &[]),
        (BinOp::Ne, &[]),
        (BinOp::Lt, &[]),
        (BinOp::Le, &[]),
        (BinOp::Gt, &[]),
        (BinOp::Ge, &[]),
    ];
    for t in [IntTy::U8, IntTy::I32, IntTy::U64, IntTy::I64] {
        for (op, want) in cases {
            let (p, _) = samples::binary_op(*op, t);
            assert_eq!(op_ids(&p), *want, "{op:?} at {t}");
        }
    }
}

#[test]
fn unary_operations_and_casts() {
    let (p, _) = samples::unary_op(UnOp::Neg, IntTy::I32);
    assert_eq!(op_ids(&p), ["#s0.overflow.1"]);
    let (p, _) = samples::unary_op(UnOp::Neg, IntTy::I8);
    assert_eq!(op_ids(&p), ["#s0.overflow.1"]);
    let (p, _) = samples::unary_op(UnOp::BitNot, IntTy::U16);
    assert!(op_ids(&p).is_empty());
    let (p, _) = samples::unary_op(UnOp::Not, IntTy::U8);
    assert!(op_ids(&p).is_empty());
    // Every value-preserving cast owes `overflow`, widening ones included.
    for (from, to) in [(IntTy::I32, IntTy::U8), (IntTy::U8, IntTy::U64), (IntTy::U64, IntTy::I64), (IntTy::I8, IntTy::I8)] {
        let (p, _) = samples::cast_op(from, to, false);
        assert_eq!(op_ids(&p), ["#s0.overflow.1"], "{from} as {to}");
        let (p, _) = samples::cast_op(from, to, true);
        assert!(op_ids(&p).is_empty(), "{from} as% {to}");
    }
}

#[test]
fn reads_constructions_and_stores_raise_nothing() {
    let mut pb = ProgramBuilder::new("one");
    let point = pb.add_struct("main", "P", &[("x", int(I32)), ("y", int(I32))], true);
    let colour = pb.add_enum("main", "C", &["R", "G"]);
    let mut f = FnBuilder::new("main", "op", Ty::Unit);
    let a = f.param("a", Ty::Array(Box::new(int(U8)), 3), ParamMode::Value);
    let p = f.local_mut("p", Ty::Struct(point));
    let (t0, t1, t2, t3, t4, t5, t6, t7) = (
        f.temp(int(I32)),
        f.temp(int(USIZE)),
        f.temp(Ty::Array(Box::new(int(U8)), 2)),
        f.temp(Ty::Array(Box::new(int(U8)), 4)),
        f.temp(opt(int(U8))),
        f.temp(opt(int(U8))),
        f.temp(Ty::Enum(colour)),
        f.temp(Ty::Array(Box::new(int(U8)), 3)),
    );
    let body = vec![
        let_(p, Rvalue::Struct { ty: point, fields: vec![cint(1, I32), cint(2, I32)] }),
        let_(t0, Rvalue::Load(pl_field(p, &[0]))),
        let_(t1, Rvalue::Len(pl(a))),
        let_(t2, Rvalue::Array(vec![cint(1, U8), cint(2, U8)])),
        let_(t3, Rvalue::Repeat { elem: cint(0, U8), len: 4 }),
        let_(t4, Rvalue::Some(cint(1, U8))),
        let_(t5, Rvalue::None),
        let_(t6, Rvalue::Variant { ty: colour, index: 1, fields: Vec::new() }),
        let_(t7, use_(copy(a))),
        assign(pl_field(p, &[1]), copy(t0)),
        ret_unit(),
    ];
    pb.add_fn(f.finish(body));
    assert!(op_ids(&finish(pb)).is_empty());
}

#[test]
fn bounds_checks_are_the_only_bounds_sites() {
    let p = one_fn(&[("a", slice(int(U32)), ParamMode::RefMut), ("i", int(USIZE), ParamMode::Value)], Ty::Unit, |f, ps| {
        let (c, v) = (f.temp(int(USIZE)), f.temp(int(U32)));
        vec![
            bounds_check(c, copy(ps[1]), pl(ps[0])),
            let_(v, Rvalue::Load(pl_index(pl(ps[0]), c))),
            assign(pl_index(pl(ps[0]), c), copy(v)),
            ret_unit(),
        ]
    });
    assert_eq!(op_ids(&p), ["#s0.bounds.1"]);
}

#[test]
fn coercions() {
    let mut pb = ProgramBuilder::new("one");
    let pct = pb.add_refine("main", "Pct", int(U8), s_le(s_lift(s_self(int(U8))), s_int(100)));
    let small = pb.add_refine("main", "Small", Ty::Refined(pct), s_le(s_lift(s_self(Ty::Refined(pct))), s_int(10)));
    let mut f = FnBuilder::new("main", "op", Ty::Unit);
    let x = f.param("x", int(U8), ParamMode::Value);
    let (a, b, c) = (f.temp(Ty::Refined(small)), f.temp(Ty::Refined(pct)), f.temp(int(U8)));
    pb.add_fn(f.finish(vec![
        // u8 → Small: both predicates, base outward.
        let_(a, Rvalue::Coerce(copy(x))),
        // Small → Pct: weakening raises nothing.
        let_(b, Rvalue::Coerce(copy(a))),
        // Pct → u8: weakening.
        let_(c, Rvalue::Coerce(copy(b))),
        ret_unit(),
    ]));
    let p = finish(pb);
    assert_eq!(op_ids(&p), ["#s0.refinement.1", "#s0.refinement.2"]);
    let obs = enumerate(&p).unwrap();
    let b = emit(&p, &obs).unwrap();
    // The second predicate is stated with the first available.
    let g = b.goal("main::op#s0.refinement.2").unwrap();
    assert!(g.statement.contains("(h2 : x0_x ≤ (100 : Int)) →\n  x0_x ≤ (10 : Int)"), "{}", g.statement);
    // The refinement types themselves raise nothing (their predicates are total).
    assert!(ids(&p, "main::Pct").is_empty());
}

#[test]
fn calls_returns_and_unreachable() {
    let mut pb = ProgramBuilder::new("one");
    let mut g = FnBuilder::new("main", "g", int(U8));
    let y = g.param("y", int(U8), ParamMode::Value);
    g.requires(s_lt(s_lift(g.var(y)), s_int(10)));
    g.requires_from(s_gt(s_lift(g.var(y)), s_int(0)), ClauseOrigin::Refinement);
    g.ensures(s_eq(s_lift(g.result()), s_lift(g.var(y))));
    g.ensures_from(s_gt(s_lift(g.result()), s_int(0)), ClauseOrigin::Refinement);
    g.ensures_from(s_gt(s_lift(g.result()), s_int(0)), ClauseOrigin::Refinement);
    let gid = pb.add_fn(g.finish(vec![ret(copy(y))]));
    let mut f = FnBuilder::new("main", "op", Ty::Unit);
    let r = f.temp(int(U8));
    pb.add_fn(f.finish(vec![call(Some(r), gid, vec![Arg::Value(cint(3, U8))]), unreachable()]));
    let p = finish(pb);
    assert_eq!(op_ids(&p), ["#s0.precondition.1", "#s0.refinement.1", "#s1.unreachable.1"]);
    // At the return: one postcondition, the identical expanded refinement raised once.
    assert_eq!(ids(&p, "main::g"), ["#s0.postcondition.1", "#s0.refinement.1"]);
}

#[test]
fn self_recursion_owes_descent() {
    let p = samples::factorial();
    let fact = ids(&p, "main::fact");
    assert!(fact.contains(&"#s4.precondition.1".to_string()) && fact.contains(&"#s4.termination.1".to_string()), "{fact:?}");
    let pos = |s: &str| fact.iter().position(|x| x == s).unwrap();
    assert!(pos("#s4.precondition.1") < pos("#s4.termination.1"));
}

#[test]
fn loops() {
    // fill: one invariant, no partial operations in it.
    let p = samples::aggregates();
    assert_eq!(
        ids(&p, "main::fill"),
        ["#s1.invariant_entry.1", "#s1.invariant_preserved.1", "#s1.termination.1", "#s4.bounds.1", "#s6.overflow.1"]
    );
    // binary search: entry obligations, step-2 definedness, back edge — all at the loop.
    let p = samples::binary_search();
    let at3: Vec<String> = ids(&p, "main::binary_search").into_iter().filter(|s| s.starts_with("#s3.")).collect();
    assert_eq!(
        at3,
        [
            "#s3.invariant_entry.1",
            "#s3.spec_wf.1",
            "#s3.invariant_entry.2",
            "#s3.spec_wf.2",
            "#s3.invariant_entry.3",
            "#s3.spec_wf.3",
            "#s3.spec_wf.4",
            "#s3.invariant_preserved.1",
            "#s3.spec_wf.5",
            "#s3.invariant_preserved.2",
            "#s3.spec_wf.6",
            "#s3.invariant_preserved.3",
            "#s3.termination.1",
        ]
    );
}

#[test]
fn a_loop_whose_head_never_falls_through() {
    let p = one_fn(&[], Ty::Unit, |f, _| {
        let i = f.local_mut("i", int(U32));
        vec![
            let_(i, use_(cint(0, U32))),
            while_(vec![ret_unit()], cbool(false), vec![s_bool(true)], vec![s_int(0)], vec![]),
        ]
    });
    // Entry and head only: no condition read, back edge or continuation.
    assert_eq!(op_ids(&p), ["#s1.invariant_entry.1"]);
}

#[test]
fn ghost_statements() {
    let mut pb = ProgramBuilder::new("one");
    let mut l = LemmaBuilder::new("main", "pos");
    let n = l.param("n", Ty::MathInt);
    l.requires(s_gt(l.var(n), s_int(0)));
    l.ensures(s_ge(l.var(n), s_int(1)));
    let lid = pb.add_lemma(l.finish(Some(vec![])));
    let mut f = FnBuilder::new("main", "op", Ty::Unit);
    let x = f.param("x", int(U8), ParamMode::Value);
    let g = f.ghost_local("g", Ty::MathInt);
    let i = f.binder("i", Ty::MathNat);
    let xs = s_lift(f.var(x));
    pb.add_fn(f.finish(vec![
        assert_(s_ge(xs.clone(), s_int(0))),
        ghost(GhostKind::AssertBy { prop: s_ge(xs.clone(), s_int(0)), steps: vec![] }),
        ghost(GhostKind::AssertForall {
            binders: vec![i.clone()],
            guard: Some(s_lt(s_lift(s_bound(&i)), s_int(3))),
            prop: s_lt(s_lift(s_bound(&i)), s_int(4)),
            steps: vec![],
        }),
        ghost(GhostKind::Assume { prop: s_gt(xs.clone(), s_int(0)) }),
        ghost(GhostKind::Let { dst: g, value: s_add(xs.clone(), s_int(1)) }),
        ghost(GhostKind::LemmaCall { lemma: lid, args: vec![s_add(xs.clone(), s_int(1))] }),
        ghost(GhostKind::If { cond: s_gt(xs.clone(), s_int(5)), then_steps: vec![], else_steps: vec![] }),
        ret_unit(),
    ]));
    let p = finish(pb);
    assert_eq!(op_ids(&p), ["#s0.assert.1", "#s1.assert.1", "#s2.assert.1", "#s5.precondition.1"]);
    // The lemma: its conclusion after its (empty) body.
    assert_eq!(ids(&p, "main::pos"), ["#d.lemma.1"]);
    // The assume puts the function in the ledger.
    let obs = enumerate(&p).unwrap();
    assert_eq!(obs.ledger.len(), 1);
    assert_eq!(obs.ledger[0].id, "main::op#s3");
    assert!(obs.list.iter().filter(|o| o.item == "main::op").all(|o| o.depends_on == ["main::op#s3"]));
}

#[test]
fn specification_partiality() {
    // spec fn h(s: Seq<u8>, i: int, d: int) -> u8 requires 0 <= i && i < s.len()
    //     { (s[i] / d) as a nat coerced back… } — every partial operation is one goal.
    let mut pb = ProgramBuilder::new("one");
    let mut sf = SpecFnBuilder::new("main", "h", Ty::MathInt);
    let s = sf.param("s", seq(int(U8)));
    let i = sf.param("i", Ty::MathInt);
    let d = sf.param("d", Ty::MathInt);
    sf.requires(s_and(s_le(s_int(0), sf.var(i)), s_lt(sf.var(i), s_len(sf.var(s)))));
    let body = s_add(
        s_div(s_lift(s_index(sf.var(s), sf.var(i))), sf.var(d)),
        s_len(s_subrange(sf.var(s), s_int(0), sf.var(i))),
    );
    pb.add_spec_fn(sf.finish(None, body));
    let p = finish(pb);
    assert_eq!(ids(&p, "main::h"), ["#d.spec_wf.1", "#d.spec_wf.2", "#d.spec_wf.3"]);
}

#[test]
fn spec_function_result_wf() {
    // `spec fn id(x: u8) -> u8 { x }` has its result goal; an `int` result has none.
    let mut pb = ProgramBuilder::new("one");
    let mut sf = SpecFnBuilder::new("main", "id", int(U8));
    let x = sf.param("x", int(U8));
    let body = sf.var(x);
    pb.add_spec_fn(sf.finish(None, body));
    let mut sf = SpecFnBuilder::new("main", "big", Ty::MathInt);
    let x = sf.param("x", int(U8));
    let body = s_lift(sf.var(x));
    pb.add_spec_fn(sf.finish(None, body));
    let p = finish(pb);
    assert_eq!(ids(&p, "main::id"), ["#d.refinement.1"]);
    assert!(ids(&p, "main::big").is_empty());
}

#[test]
fn refinement_type_predicates() {
    let mut pb = ProgramBuilder::new("one");
    pb.add_refine("main", "R", int(U8), s_gt(s_div(s_int(1), s_lift(s_self(int(U8)))), s_int(0)));
    let p = finish(pb);
    assert_eq!(ids(&p, "main::R"), ["#d.spec_wf.1"]);
    let obs = enumerate(&p).unwrap();
    let b = emit(&p, &obs).unwrap();
    assert_eq!(
        b.goal_names[0].statement,
        "∀ (self0 : Int),\n  (h1 : ((0 : Int) ≤ self0) ∧ (self0 ≤ (255 : Int))) →\n  self0 ≠ (0 : Int)"
    );
}

#[test]
fn constants_raise_nothing() {
    let mut pb = ProgramBuilder::new("one");
    pb.add_const("main", "K", int(U8), s_mint(300 - 100, U8));
    let p = finish(pb);
    let obs = enumerate(&p).unwrap();
    assert!(obs.list.is_empty());
    assert!(!emit(&p, &obs).unwrap().defs.contains("K"));
}

#[test]
fn examples() {
    let p = samples::transfer();
    // No `spec_wf` (closed literals), then entry/outcome `wf`, no `requires`, the ensures.
    assert_eq!(ids(&p, "main::@example1"), ["#d.example.1", "#d.example.2"]);
    let p = samples::binary_search();
    assert_eq!(ids(&p, "main::@example1"), ["#d.example.1", "#d.example.2", "#d.example.3"]);
}

#[test]
fn every_class_is_reachable() {
    use std::collections::BTreeSet;
    let mut seen = BTreeSet::new();
    let mut add = |p: Program| {
        for o in enumerate(&p).unwrap().list {
            seen.insert(o.class);
        }
    };
    for (_, p) in samples::all() {
        add(p);
    }
    add(samples::binary_op(BinOp::Shl, IntTy::U32).0);
    add(wildcard_match_self_call());
    add(refined_write_through_mut());
    add(exists_nat_minus_one());
    let mut pb = ProgramBuilder::new("one");
    let mut l = LemmaBuilder::new("main", "t");
    l.ensures(s_bool(true));
    pb.add_lemma(l.finish(Some(vec![])));
    add(finish(pb));
    // Rules version 1 raises every class it knows; the classes of ch. 04 §9.1 are covered by
    // the rules-version-2 tests.
    let missing: Vec<&str> = Class::ALL.iter().filter(|c| c.since() == Rules::V1 && !seen.contains(c)).map(|c| c.as_str()).collect();
    assert!(missing.is_empty(), "classes never produced: {missing:?}");
    assert!(seen.iter().all(|c| c.since() == Rules::V1), "rules version 1 raised a rules-version-2 class");
}
