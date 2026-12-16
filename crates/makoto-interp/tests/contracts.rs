//! Dynamic contract checking: a violation of each clause kind, with its obligation identity;
//! unknown results; domain violations; constants; examples; `assert forall`.

use makoto_core::*;
use makoto_interp::*;
use makoto_validate::build::*;
use makoto_validate::samples;

const U8: IntTy = IntTy::U8;
const U64: IntTy = IntTy::U64;
const USIZE: IntTy = IntTy::Usize;

fn int(v: i128, t: IntTy) -> Value {
    Value::Int(v, t)
}

fn u8t() -> Ty {
    Ty::Int(U8)
}

fn finish(mut pb: ProgramBuilder) -> Program {
    let main = pb.add_fn(FnBuilder::new("main", "main", Ty::Unit).finish(vec![ret_unit()]));
    pb.set_entry(main);
    let p = pb.finish();
    if let Err(ds) = makoto_validate::validate(&p) {
        panic!("fixture is ill-formed: {:#?}", ds.iter().map(|d| d.message.clone()).collect::<Vec<_>>());
    }
    p
}

fn run(p: &Program, name: &str, args: &[Value]) -> Run {
    let f = find_fn(p, "main", name).unwrap();
    Interpreter::new(p).unwrap().run_function(f, args, &[], &mut Vec::new()).unwrap()
}

fn ids(records: &[CheckRecord]) -> Vec<String> {
    records.iter().map(|r| r.id.to_string()).collect()
}

/// `type Pct = u8 where self <= 100; type Small = Pct where self <= 10;`
fn refinements(pb: &mut ProgramBuilder) -> (TypeId, TypeId) {
    let pct = pb.add_refine("main", "Pct", u8t(), s_le(s_lift(s_self(u8t())), s_int(100)));
    let small = pb.add_refine("main", "Small", Ty::Refined(pct), s_le(s_lift(s_self(Ty::Refined(pct))), s_int(10)));
    (pct, small)
}

#[test]
fn precondition_at_the_call_site_then_execution_continues() {
    // caller() { let r = fact(21); return r } — 21! overflows u64 after the violation.
    let mut p = samples::factorial();
    let fact = find_fn(&p, "main", "fact").unwrap();
    let mut f = FnBuilder::new("main", "caller", Ty::Int(U64));
    let r = f.temp(Ty::Int(U64));
    p.fns.push(f.finish(vec![call(Some(r), fact, vec![Arg::Value(cint(21, U64))]), ret(copy(r))]));
    let run = run(&p, "caller", &[]);
    assert_eq!(ids(&run.violations), vec!["main::caller#s0.precondition.1"]);
    match &run.outcome {
        Outcome::Fault(f) => assert_eq!(f.id(), "main::fact#s6.overflow.1"),
        other => panic!("{other:?}"),
    }
}

#[test]
fn postcondition_and_clause_numbering_by_class() {
    let mut pb = ProgramBuilder::new("t");
    let (pct, _) = refinements(&mut pb);
    // fn lie(x: Pct) -> u8 requires x > 1, [refinement] x <= 100, requires x > 2
    //   ensures result == 1, [refinement] result <= 100, ensures result == x
    let mut f = FnBuilder::new("main", "lie", u8t());
    let x = f.param("x", Ty::Refined(pct), ParamMode::Value);
    let xl = s_lift(f.var(x));
    let rl = s_lift(f.result());
    f.requires(s_gt(xl.clone(), s_int(1)));
    f.requires_from(s_le(xl.clone(), s_int(100)), ClauseOrigin::Refinement);
    f.requires(s_gt(xl.clone(), s_int(2)));
    f.ensures(s_eq(rl.clone(), s_int(1)));
    f.ensures_from(s_le(rl.clone(), s_int(100)), ClauseOrigin::Refinement);
    f.ensures(s_eq(rl, xl));
    let w = f.temp(u8t());
    let lie = pb.add_fn(f.finish(vec![let_(w, Rvalue::Coerce(copy(x))), ret(cint(2, U8))]));
    let mut c = FnBuilder::new("main", "caller", u8t());
    let t = c.temp(u8t());
    let pv = c.temp(Ty::Refined(pct));
    pb.add_fn(c.finish(vec![
        let_(pv, Rvalue::Coerce(cint(2, U8))),
        call(Some(t), lie, vec![Arg::Value(copy(pv))]),
        ret(copy(t)),
    ]));
    let p = finish(pb);
    let r = run(&p, "caller", &[]);
    // requires: x > 1 holds, x <= 100 holds, x > 2 fails -> precondition.2;
    // ensures at `return 2` (site 1 of lie): result == 1 fails -> postcondition.1,
    // result <= 100 holds (refinement.1), result == x holds (postcondition.2).
    assert_eq!(ids(&r.violations), vec!["main::caller#s1.precondition.2", "main::lie#s1.postcondition.1"]);
    assert_eq!(r.outcome, Outcome::Returned(int(2, U8)));
    assert_eq!(r.stats.held, 1 + 2 + 2, "coercion, two requires, two ensures");
}

#[test]
fn identical_expanded_refinement_clauses_are_raised_once_per_return() {
    let mut pb = ProgramBuilder::new("t");
    let (pct, _) = refinements(&mut pb);
    // fn f(x: &mut Pct) -> u8 with `ensures x <= 100` expanded twice and `result <= 100`.
    let mut f = FnBuilder::new("main", "f", u8t());
    let x = f.param("x", Ty::Refined(pct), ParamMode::RefMut);
    let clause = s_le(s_lift(f.var(x)), s_int(100));
    let on_result = s_le(s_lift(f.result()), s_int(100));
    f.ensures_from(clause.clone(), ClauseOrigin::Refinement);
    f.ensures_from(clause, ClauseOrigin::Refinement);
    f.ensures_from(on_result, ClauseOrigin::Refinement);
    pb.add_fn(f.finish(vec![ret(cint(200, U8))]));
    let p = finish(pb);
    let r = run(&p, "f", &[int(7, U8)]);
    assert_eq!(ids(&r.violations), vec!["main::f#s0.refinement.2"]);
    assert_eq!(r.stats.held, 1);
}

#[test]
fn loop_invariants_on_entry_and_on_every_back_edge() {
    // fn f(start: u8) { let mut i = start; while i < 6 invariant i <= 3 decreases 6 - i { i = i + 1 } }
    let mut pb = ProgramBuilder::new("t");
    let mut f = FnBuilder::new("main", "f", Ty::Unit);
    let start = f.param("start", u8t(), ParamMode::Value);
    let i = f.local_mut("i", u8t());
    let c = f.temp(Ty::Bool);
    let n = f.temp(u8t());
    let inv = s_le(s_lift(f.var(i)), s_int(3));
    let m = s_sub(s_int(6), s_lift(f.var(i)));
    pb.add_fn(f.finish(vec![
        let_(i, use_(copy(start))),
        while_(
            vec![let_(c, bin(BinOp::Lt, copy(i), cint(6, U8)))],
            copy(c),
            vec![inv],
            vec![m],
            vec![let_(n, bin(BinOp::Add, copy(i), cint(1, U8))), assign(pl(i), copy(n))],
        ),
        ret_unit(),
    ]));
    let p = finish(pb);
    let r = run(&p, "f", &[int(5, U8)]);
    assert_eq!(ids(&r.violations), vec!["main::f#s1.invariant_entry.1", "main::f#s1.invariant_preserved.1"]);
    let r = run(&p, "f", &[int(0, U8)]);
    // i = 4, 5, 6 at the 4th, 5th and 6th pre-head states.
    assert_eq!(ids(&r.violations), vec!["main::f#s1.invariant_preserved.1"; 3]);
    assert_eq!(r.outcome, Outcome::Returned(Value::Unit));
}

#[test]
fn binary_search_termination_mutant() {
    // Acceptance fixture #1: `lo = mid + 1` replaced by `lo = mid`.
    let mut p = samples::binary_search();
    let f = find_fn(&p, "main", "binary_search").unwrap();
    let func = &mut p.fns[f.index()];
    let mid = LocalId(func.locals.iter().position(|d| d.origin == LocalOrigin::Source { name: "mid".into(), shadow: 0 }).unwrap() as u32);
    fn patch(b: &mut [Stmt], mid: LocalId) {
        for s in b {
            match &mut s.kind {
                StmtKind::Assign { place, src } if place.local == LocalId(2) => *src = Operand::Copy(mid),
                StmtKind::If { then_block, else_block, .. } => {
                    patch(then_block, mid);
                    patch(else_block, mid);
                }
                StmtKind::While { body, .. } => patch(body, mid),
                _ => {}
            }
        }
    }
    patch(func.body.as_mut().unwrap(), mid);
    let interp = Interpreter::new(&p).unwrap().with_limits(Limits { max_steps: 20_000, ..Limits::default() });
    let arr = Value::Array([1, 3, 5].iter().map(|v| int(*v, IntTy::U32)).collect());
    let r = interp.run_function(f, &[arr, int(4, IntTy::U32)], &[], &mut Vec::new()).unwrap();
    assert_eq!(r.outcome, Outcome::ResourceLimit(ResourceLimit::Steps(20_000)));
    assert!(!r.violations.is_empty());
    assert!(r.violations.iter().all(|v| v.id.to_string() == "main::binary_search#s3.termination.1"), "{:#?}", r.violations);
}

#[test]
fn recursion_without_descent() {
    // fn f(n: u64) -> u64 decreases n { if n == 0 { return 0 } let r = f(n); return r }
    let mut pb = ProgramBuilder::new("t");
    let id = pb.reserve_fn();
    let mut f = FnBuilder::new("main", "f", Ty::Int(U64));
    let n = f.param("n", Ty::Int(U64), ParamMode::Value);
    f.decreases(s_lift(f.var(n)));
    let z = f.temp(Ty::Bool);
    let r = f.temp(Ty::Int(U64));
    pb.define_fn(
        id,
        f.finish(vec![
            let_(z, bin(BinOp::Eq, copy(n), cint(0, U64))),
            if_(copy(z), vec![ret(cint(0, U64))], vec![]),
            call(Some(r), id, vec![Arg::Value(copy(n))]),
            ret(copy(r)),
        ]),
    );
    let p = finish(pb);
    let interp = Interpreter::new(&p).unwrap().with_limits(Limits { max_call_depth: 50, ..Limits::default() });
    let r = interp.run_function(id, &[int(3, U64)], &[], &mut Vec::new()).unwrap();
    assert_eq!(r.outcome, Outcome::ResourceLimit(ResourceLimit::CallDepth(50)));
    assert_eq!(r.violations.len(), 50, "one per attempted call, the last refused by the depth limit");
    assert!(r.violations.iter().all(|v| v.id.to_string() == "main::f#s3.termination.1"));
}

#[test]
fn assertions_fail_unknown_and_ill_defined_are_distinct() {
    // fn f(a: [u32; 3]) { assert a[0] == 1; assert forall |k: int| k == k;
    //   assert a[5] == 0; assert a[1] == 9; }
    let mut pb = ProgramBuilder::new("t");
    let mut f = FnBuilder::new("main", "f", Ty::Unit);
    let a = f.param("a", Ty::Array(Box::new(Ty::Int(IntTy::U32)), 3), ParamMode::Value);
    let va = s_view(f.var(a));
    let k = f.binder("k", Ty::MathInt);
    let unbounded = s_forall(vec![k.clone()], s_eq(s_bound(&k), s_bound(&k)));
    let at = |i: i128| s_lift(s_index(va.clone(), s_int(i)));
    pb.add_fn(f.finish(vec![
        assert_(s_eq(at(0), s_int(1))),
        assert_(unbounded),
        assert_(s_eq(at(5), s_int(0))),
        assert_(s_eq(at(1), s_int(9))),
        ret_unit(),
    ]));
    let p = finish(pb);
    let arr = Value::Array([1, 2, 3].iter().map(|v| int(*v, IntTy::U32)).collect());
    let r = run(&p, "f", &[arr]);
    assert_eq!(ids(&r.violations), vec!["main::f#s3.assert.1"]);
    assert_eq!(ids(&r.unknown), vec!["main::f#s1.assert.1"]);
    assert_eq!(r.domain_violations.len(), 1);
    assert_eq!(r.domain_violations[0].check.as_ref().unwrap().to_string(), "main::f#s2.assert.1");
    assert_eq!(r.stats, CheckStats { held: 1, failed: 1, unknown: 1, ill_defined: 1, unexplored_ghost_branches: 0 });
    assert!(!r.contracts_ok());
}

#[test]
fn short_circuit_guards_well_definedness() {
    // assert i < 3 ==> a[i] == 0, with i = 7: the index is never evaluated.
    let mut pb = ProgramBuilder::new("t");
    let mut f = FnBuilder::new("main", "f", Ty::Unit);
    let a = f.param("a", Ty::Array(Box::new(u8t()), 3), ParamMode::Value);
    let i = f.param("i", Ty::Int(USIZE), ParamMode::Value);
    let il = s_lift(f.var(i));
    let prop = s_implies(s_lt(il.clone(), s_int(3)), s_eq(s_lift(s_index(s_view(f.var(a)), il.clone())), s_int(0)));
    // Unknown left operand: `(forall |k: int| …) || true` is true.
    let k = f.binder("k", Ty::MathInt);
    let unknown_or_true = s_or(s_forall(vec![k.clone()], s_eq(s_bound(&k), s_bound(&k))), s_bool(true));
    let k2 = f.binder("k", Ty::MathInt);
    // Unknown left operand guarding an ill-defined right operand: unknown, not ill-defined.
    let unknown_and_bad = s_and(s_forall(vec![k2.clone()], s_eq(s_bound(&k2), s_bound(&k2))), s_eq(s_lift(s_index(s_view(f.var(a)), il)), s_int(0)));
    pb.add_fn(f.finish(vec![assert_(prop), assert_(unknown_or_true), assert_(unknown_and_bad), ret_unit()]));
    let p = finish(pb);
    let arr = Value::Array(vec![int(0, U8); 3]);
    let r = run(&p, "f", &[arr, int(7, USIZE)]);
    assert_eq!(r.stats.held, 2);
    assert_eq!(ids(&r.unknown), vec!["main::f#s2.assert.1"]);
    assert!(r.domain_violations.is_empty() && r.violations.is_empty());
}

#[test]
fn moved_results_retain_postconditions_and_ordered_aggregate_well_formedness_checks() {
    let mut pb = ProgramBuilder::new("t");
    let (pct, _) = refinements(&mut pb);
    let field = Ty::Refined(pct);
    let record = pb.add_struct("main", "Packet", &[("tag", field.clone())], false);
    let packet = Ty::Struct(record);
    let bytes = Ty::Array(Box::new(field.clone()), 1);
    let mut f = FnBuilder::new("main", "relay", packet.clone());
    let x = f.param("packet", packet, ParamMode::Value);
    f.param("other", bytes.clone(), ParamMode::RefMut);
    let tag = s_lift(s_field(f.result(), 0, field.clone()));
    f.ensures(s_eq(tag.clone(), s_lift(s_field(f.var(x), 0, field))));
    f.ensures(s_le(tag, s_int(10)));
    pb.add_fn(f.finish(vec![ret(mov(x))]));
    let mut g = FnBuilder::new("main", "unobserved_result", u8t());
    g.param("other", bytes, ParamMode::RefMut);
    pb.add_fn(g.finish(vec![ret(cint(7, U8))]));
    let p = finish(pb);
    let original = Value::Struct(record, vec![int(200, U8)]);
    let referent = Value::Array(vec![int(201, U8)]);
    let r = run(&p, "relay", &[original.clone(), referent.clone()]);
    assert_eq!(r.outcome, Outcome::Returned(original));
    assert_eq!(r.referents, vec![None, Some(referent.clone())]);
    assert_eq!(r.stats.held, 1);
    assert_eq!(ids(&r.violations), vec![
        "main::relay#s0.postcondition.2", "main::relay#s0.refinement.1", "main::relay#s0.refinement.2",
    ]);
    let r = run(&p, "unobserved_result", &[referent]);
    assert_eq!(r.outcome, Outcome::Returned(int(7, U8)));
    assert_eq!(ids(&r.violations), vec!["main::unobserved_result#s0.refinement.1"]);
}

#[test]
fn refinements_at_coercions_and_at_returns() {
    let mut pb = ProgramBuilder::new("t");
    let (pct, small) = refinements(&mut pb);
    // fn f(x: u8) -> [Pct; 2] { let s: Small = coerce(x); let p: Pct = coerce(x); return [p, p] }
    let mut f = FnBuilder::new("main", "f", Ty::Array(Box::new(Ty::Refined(pct)), 2));
    let x = f.param("x", u8t(), ParamMode::Value);
    let s = f.local("s", Ty::Refined(small));
    let p = f.local("p", Ty::Refined(pct));
    let arr = f.temp(Ty::Array(Box::new(Ty::Refined(pct)), 2));
    pb.add_fn(f.finish(vec![
        let_(s, Rvalue::Coerce(copy(x))),
        let_(p, Rvalue::Coerce(copy(x))),
        let_(arr, Rvalue::Array(vec![copy(p), copy(p)])),
        ret(copy(arr)),
    ]));
    let prog = finish(pb);
    // 50: Pct holds, Small fails (the second predicate of the chain, base to outermost).
    let r = run(&prog, "f", &[int(50, U8)]);
    assert_eq!(ids(&r.violations), vec!["main::f#s0.refinement.2"]);
    // 200: both predicates fail at s0, Pct fails at s1, the result's wf fails at the return.
    let r = run(&prog, "f", &[int(200, U8)]);
    assert_eq!(
        ids(&r.violations),
        vec!["main::f#s0.refinement.1", "main::f#s0.refinement.2", "main::f#s1.refinement.1", "main::f#s3.refinement.1"]
    );
    assert_eq!(r.outcome, Outcome::Returned(Value::Array(vec![int(200, U8), int(200, U8)])));
    assert!(run(&prog, "f", &[int(5, U8)]).contracts_ok());
}

#[test]
fn lemma_calls_check_requires_and_the_conclusion_instance() {
    let mut pb = ProgramBuilder::new("t");
    // lemma l(x: int) requires x >= 0 ensures x + 1 > 1 {}
    let mut lb = LemmaBuilder::new("main", "l");
    let x = lb.param("x", Ty::MathInt);
    lb.requires(s_ge(lb.var(x), s_int(0)));
    lb.ensures(s_gt(s_add(lb.var(x), s_int(1)), s_int(1)));
    let l = pb.add_lemma(lb.finish(Some(vec![])));
    let mut f = FnBuilder::new("main", "f", Ty::Unit);
    let a = f.param("a", Ty::Int(IntTy::I32), ParamMode::Value);
    let arg = s_lift(f.var(a));
    pb.add_fn(f.finish(vec![ghost(GhostKind::LemmaCall { lemma: l, args: vec![arg] }), ret_unit()]));
    let p = finish(pb);
    let r = run(&p, "f", &[int(-5, IntTy::I32)]);
    assert_eq!(ids(&r.violations), vec!["main::f#s0.precondition.1", "main::l#d.lemma.1"]);
    let r = run(&p, "f", &[int(0, IntTy::I32)]);
    assert_eq!(ids(&r.violations), vec!["main::l#d.lemma.1"]);
    assert!(run(&p, "f", &[int(3, IntTy::I32)]).contracts_ok());
}

#[test]
fn assert_forall_enumerates_ranged_binders() {
    let mut pb = ProgramBuilder::new("t");
    let mut f = FnBuilder::new("main", "f", Ty::Unit);
    let n = f.param("n", Ty::Int(USIZE), ParamMode::Value);
    let hi = s_lift(f.var(n));
    let i = f.range_binder("i", s_int(0), hi);
    let j = f.range_binder("j", s_bound(&i), s_int(4));
    // assert forall |i in 0..n, j in i..4| i <= j && i < 3
    let prop = s_and(s_le(s_bound(&i), s_bound(&j)), s_lt(s_bound(&i), s_int(3)));
    let k = f.binder("k", Ty::Int(U8));
    let typed = GhostKind::AssertForall { binders: vec![k.clone()], guard: None, prop: s_eq(s_bound(&k), s_bound(&k)), steps: vec![] };
    pb.add_fn(f.finish(vec![
        ghost(GhostKind::AssertForall { binders: vec![i, j], guard: None, prop, steps: vec![] }),
        ghost(typed),
        ret_unit(),
    ]));
    let p = finish(pb);
    let r = run(&p, "f", &[int(3, USIZE)]);
    assert!(r.violations.is_empty());
    assert_eq!(ids(&r.unknown), vec!["main::f#s1.assert.1"]);
    let r = run(&p, "f", &[int(4, USIZE)]);
    assert_eq!(ids(&r.violations), vec!["main::f#s0.assert.1"]);
}

#[test]
fn recursive_spec_functions_and_their_limits() {
    // spec fn sum(s: Seq<u64>) -> int decreases s.len()
    //   { if s.len() == 0 { 0 } else { sum(s.subrange(0, s.len() - 1)) + s[s.len() - 1] } }
    let mut pb = ProgramBuilder::new("t");
    let seq = Ty::Seq(Box::new(Ty::Int(U64)));
    let sum = pb.reserve_spec_fn();
    let mut sf = SpecFnBuilder::new("main", "sum", Ty::MathInt);
    let s = sf.param("s", seq.clone());
    let len = s_len(sf.var(s));
    sf.decreases(len.clone());
    let last = s_sub(len.clone(), s_int(1));
    let body = s_if(
        s_eq(len.clone(), s_int(0)),
        s_int(0),
        s_add(
            s_call(sum, vec![s_subrange(sf.var(s), s_int(0), last.clone())], Ty::MathInt),
            s_lift(s_index(sf.var(s), last)),
        ),
    );
    pb.define_spec_fn(sum, sf.finish(Some(sum), body));
    let mut f = FnBuilder::new("main", "f", Ty::Unit);
    let a = f.param("a", Ty::Slice(Box::new(Ty::Int(U64))), ParamMode::Ref);
    let expected = f.param("expected", Ty::Int(U64), ParamMode::Value);
    let call_sum = s_call(sum, vec![s_view(f.var(a))], Ty::MathInt);
    let e = s_lift(f.var(expected));
    pb.add_fn(f.finish(vec![assert_(s_eq(call_sum, e)), ret_unit()]));
    let p = finish(pb);
    let small: Vec<Value> = (1..=4).map(|v| int(v, U64)).collect();
    let r = run(&p, "f", &[Value::Array(small), int(10, U64)]);
    assert!(r.contracts_ok() && r.unknown.is_empty() && r.stats.held == 1, "{r:#?}");
    let big: Vec<Value> = (0..1500).map(|_| int(1, U64)).collect();
    let r = run(&p, "f", &[Value::Array(big), int(1500, U64)]);
    assert_eq!(r.unknown.len(), 1, "depth limit 1000 reached: unknown, never a verdict");
    let interp = Interpreter::new(&p).unwrap().with_limits(Limits { max_spec_depth: 4000, ..Limits::default() });
    let big: Vec<Value> = (0..1500).map(|_| int(1, U64)).collect();
    let f = find_fn(&p, "main", "f").unwrap();
    let r = interp.run_function(f, &[Value::Array(big), int(1500, U64)], &[], &mut Vec::new()).unwrap();
    assert_eq!(r.stats.held, 1);
}

#[test]
fn repeated_prefix_checks_preserve_depth_and_step_limits() {
    let mut pb = ProgramBuilder::new("t");
    let count = pb.reserve_spec_fn();
    let mut sf = SpecFnBuilder::new("main", "count", Ty::MathInt);
    let n = sf.param("n", Ty::MathInt);
    sf.decreases(sf.var(n));
    let prev = s_call(count, vec![s_sub(sf.var(n), s_int(1))], Ty::MathInt);
    let body = s_if(s_eq(sf.var(n), s_int(0)), s_int(0), s_add(prev, s_int(1)));
    pb.define_spec_fn(count, sf.finish(Some(count), body));
    let check = |n| assert_(s_eq(s_call(count, vec![s_int(n)], Ty::MathInt), s_int(n)));
    let f = FnBuilder::new("main", "f", Ty::Unit);
    let id = pb.add_fn(f.finish(vec![check(1), check(1), check(2), ret_unit()]));
    let p = finish(pb);
    for limits in [
        Limits { max_spec_depth: 2, ..Limits::default() },
        Limits { max_spec_steps: 24, ..Limits::default() },
    ] {
        let interp = Interpreter::new(&p).unwrap().with_limits(limits);
        let r = interp.run_function(id, &[], &[], &mut Vec::new()).unwrap();
        assert_eq!(r.stats.held, 2);
        assert_eq!(ids(&r.unknown), vec!["main::f#s2.assert.1"]);
    }
}

#[test]
fn masked_depth_failure_cannot_hide_a_later_domain_error() {
    let mut pb = ProgramBuilder::new("t");
    let inner = pb.reserve_spec_fn();
    let mut sf = SpecFnBuilder::new("main", "inner", Ty::Bool);
    let n = sf.param("n", Ty::MathInt);
    sf.decreases(sf.var(n));
    let prev = s_call(inner, vec![s_sub(sf.var(n), s_int(1))], Ty::Bool);
    let fault = s_eq(s_div(s_int(1), s_int(0)), s_int(0));
    let body = s_if(s_eq(sf.var(n), s_int(0)), fault, s_or(prev, s_bool(true)));
    pb.define_spec_fn(inner, sf.finish(Some(inner), body));
    let call = s_call(inner, vec![s_int(1)], Ty::Bool);
    let outer = SpecFnBuilder::new("main", "outer", Ty::Bool);
    let outer = pb.add_spec_fn(outer.finish(None, call.clone()));
    let f = FnBuilder::new("main", "f", Ty::Unit);
    let id = pb.add_fn(f.finish(vec![assert_(s_call(outer, vec![], Ty::Bool)), assert_(call), ret_unit()]));
    let p = finish(pb);
    let interp = Interpreter::new(&p).unwrap().with_limits(Limits { max_spec_depth: 2, ..Limits::default() });
    let r = interp.run_function(id, &[], &[], &mut Vec::new()).unwrap();
    assert_eq!(r.stats.held, 1);
    assert_eq!(r.domain_violations.len(), 1);
}

#[test]
fn spec_function_requires_are_well_definedness_conditions() {
    let mut pb = ProgramBuilder::new("t");
    let mut sf = SpecFnBuilder::new("main", "inv", Ty::MathInt);
    let x = sf.param("x", Ty::MathInt);
    sf.requires(s_ne(sf.var(x), s_int(0)));
    let body = s_div(s_int(100), sf.var(x));
    let inv = pb.add_spec_fn(sf.finish(None, body));
    let mut f = FnBuilder::new("main", "f", Ty::Unit);
    let a = f.param("a", Ty::Int(IntTy::I32), ParamMode::Value);
    let c = s_call(inv, vec![s_lift(f.var(a))], Ty::MathInt);
    pb.add_fn(f.finish(vec![assert_(s_gt(c, s_int(0))), ret_unit()]));
    let p = finish(pb);
    let r = run(&p, "f", &[int(0, IntTy::I32)]);
    assert!(r.violations.is_empty());
    assert_eq!(r.domain_violations.len(), 1, "{r:#?}");
    assert!(r.domain_violations[0].reason.contains("main::inv"));
    assert_eq!(run(&p, "f", &[int(-3, IntTy::I32)]).violations.len(), 1, "100 / -3 is -33 (Euclidean), not positive");
}

#[test]
fn constants_are_rechecked_as_a_front_end_self_check() {
    let mut pb = ProgramBuilder::new("t");
    let (pct, small) = refinements(&mut pb);
    pb.add_const("main", "OK", Ty::Refined(pct), s_coerce(s_mint(50, U8), Ty::Refined(pct)));
    // The front end would have rejected these; the validator checks only their shape.
    pb.add_const("main", "BAD", Ty::Refined(small), s_coerce(s_mint(50, U8), Ty::Refined(small)));
    let arr = Ty::Array(Box::new(Ty::Refined(pct)), 2);
    let elems = vec![s_coerce(s_mint(1, U8), Ty::Refined(pct)), s_coerce(s_mint(101, U8), Ty::Refined(pct))];
    pb.add_const("main", "ARR", arr.clone(), s_array(Ty::Refined(pct), elems));
    let p = finish(pb);
    let interp = Interpreter::new(&p).unwrap();
    let c = interp.check_constants().unwrap();
    let names: Vec<String> = c.inconsistencies.iter().map(|i| i.constant.to_string()).collect();
    assert_eq!(names, vec!["main::BAD", "main::ARR"]);
    assert!(c.inconsistencies.iter().all(|i| i.reason.starts_with("front end admitted a constant that violates its type")));
    assert!(c.undecided.is_empty());
    assert!(!c.ok());
    let t = interp.run_tests(&mut Vec::new()).unwrap();
    assert_eq!(t.constants, c);
}

#[test]
fn examples_that_the_contract_contradicts() {
    let mut p = samples::transfer();
    let m64 = |v: i128| s_mint(v, U64);
    // A positive example the contract forbids: success must apply the debit.
    p.examples[0].args[0].after = Some(m64(71));
    // A negative example that the contract admits (so `!=` fails).
    p.examples[1].outcome = Some(s_bool(true));
    let r = Interpreter::new(&p).unwrap().run_examples(&mut Vec::new()).unwrap();
    let verdicts: Vec<(String, Verdict)> =
        r.examples[0].checks.iter().chain(&r.examples[1].checks).map(|c| (c.id.to_string(), c.verdict.clone())).collect();
    assert_eq!(
        verdicts,
        vec![
            ("main::@example1#d.example.1".into(), Verdict::Holds),
            ("main::@example1#d.example.2".into(), Verdict::Fails),
            ("main::@example2#d.example.1".into(), Verdict::Holds),
            ("main::@example2#d.example.2".into(), Verdict::Fails),
        ]
    );
    // The callee itself behaved: its actual outcome satisfies the contract.
    assert!(r.examples[0].run.as_ref().unwrap().contracts_ok());
    assert_eq!(r.examples[0].stated_outcome_matches, Some(false));
    let diff = r.examples[0].difference.as_ref().unwrap();
    assert_eq!(diff.parameter, Some(0));
    assert_eq!(diff.stated, SpecValue::int(71));
    assert_eq!(diff.observed, Some(SpecValue::int(70)));
    assert!(r.examples[1].difference.is_none());
    assert!(!r.examples[0].passed());
    assert!(r.examples[2].passed() && r.examples[3].passed());
}

#[test]
fn example_well_formedness_includes_preserved_slice_length() {
    let mut pb = ProgramBuilder::new("t");
    let mut f = FnBuilder::new("main", "touch", Ty::Unit);
    f.public();
    let a = f.param("a", Ty::Slice(Box::new(u8t())), ParamMode::RefMut);
    let _ = a;
    let touch = pb.add_fn(f.finish(vec![ret_unit()]));
    let arr = |n: usize| s_int_array(U8, &vec![1; n].iter().map(|x| *x as i128).collect::<Vec<_>>());
    pb.add_example("main", touch, vec![ex_mut(arr(2), arr(3))], None, false);
    pb.add_example("main", touch, vec![ex_mut(arr(2), arr(2))], None, true);
    let p = finish(pb);
    let r = Interpreter::new(&p).unwrap().run_examples(&mut Vec::new()).unwrap();
    assert_eq!(r.examples[0].checks[0].verdict, Verdict::Fails, "changed slice length");
    assert!(r.examples[1].passed(), "{:#?}", r.examples[1]);
}

#[test]
fn ghost_branches_on_unknown_conditions_are_not_entered() {
    let mut pb = ProgramBuilder::new("t");
    let mut f = FnBuilder::new("main", "f", Ty::Unit);
    let k = f.binder("k", Ty::MathInt);
    let cond = s_forall(vec![k.clone()], s_eq(s_bound(&k), s_bound(&k)));
    pb.add_fn(f.finish(vec![
        ghost(GhostKind::If { cond, then_steps: vec![step(GhostKind::Assert { prop: s_bool(false), hint: Hint::Auto })], else_steps: vec![] }),
        ret_unit(),
    ]));
    let p = finish(pb);
    let r = run(&p, "f", &[]);
    assert_eq!(r.stats.unexplored_ghost_branches, 1);
    assert!(r.violations.is_empty());
}

#[test]
fn ghost_lets_snapshot_values_for_later_assertions() {
    // let mut x = 1; ghost let before = x; x = 2; assert before == 1 && old(x0) == x0
    let mut pb = ProgramBuilder::new("t");
    let mut f = FnBuilder::new("main", "f", Ty::Unit);
    let x0 = f.param("x0", u8t(), ParamMode::Value);
    let x = f.local_mut("x", u8t());
    let before = f.ghost_local("before", u8t());
    let check = s_and(s_eq(f.var(before), s_mint(1, U8)), s_eq(s_old(f.var(x0)), f.var(x0)));
    let now = s_eq(f.var(x), s_mint(2, U8));
    let bx = f.var(x);
    pb.add_fn(f.finish(vec![
        let_(x, use_(cint(1, U8))),
        ghost(GhostKind::Let { dst: before, value: bx }),
        assign(pl(x), cint(2, U8)),
        assert_(check),
        assert_(now),
        ret_unit(),
    ]));
    let p = finish(pb);
    let r = run(&p, "f", &[int(9, U8)]);
    assert!(r.contracts_ok() && r.stats.held == 2, "{r:#?}");
}
