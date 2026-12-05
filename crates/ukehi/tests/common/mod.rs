//! Hand-built Core fixtures for Ukehi's tests. Every program is checked with
//! `makoto_validate::validate` before use.

#![allow(dead_code)]

use makoto_core::*;
use makoto_validate::build::*;

pub const U8: IntTy = IntTy::U8;
pub const U32: IntTy = IntTy::U32;
pub const U64: IntTy = IntTy::U64;
pub const USIZE: IntTy = IntTy::Usize;
pub const I32: IntTy = IntTy::I32;

pub fn int(t: IntTy) -> Ty {
    Ty::Int(t)
}

pub fn slice(t: Ty) -> Ty {
    Ty::Slice(Box::new(t))
}

pub fn seq(t: Ty) -> Ty {
    Ty::Seq(Box::new(t))
}

pub fn opt(t: Ty) -> Ty {
    Ty::Option(Box::new(t))
}

/// Finish a program with an empty `main::main` entry and validate it.
pub fn finish(mut pb: ProgramBuilder) -> Program {
    let main = FnBuilder::new("main", "main", Ty::Unit).finish(vec![ret_unit()]);
    let id = pb.add_fn(main);
    pb.set_entry(id);
    let p = pb.finish();
    if let Err(d) = makoto_validate::validate(&p) {
        panic!("fixture is not valid Core: {d:#?}");
    }
    p
}

/// Validate a finished program (with its own entry).
pub fn checked(p: Program) -> Program {
    if let Err(d) = makoto_validate::validate(&p) {
        panic!("fixture is not valid Core: {d:#?}");
    }
    p
}

/// A1 §10: `fn get_or_zero(a: &[u32], i: usize) -> u32 ensures i < a.len() ==> result == a[i]`.
pub fn get_or_zero() -> Program {
    let mut pb = ProgramBuilder::new("demo");
    let mut f = FnBuilder::new("main", "get_or_zero", int(U32));
    let a = f.param("a", slice(int(U32)), ParamMode::Ref);
    let i = f.param("i", int(USIZE), ParamMode::Value);
    let va = s_view(f.var(a));
    let ens = s_implies(s_lt(s_lift(f.var(i)), s_len(va.clone())), s_eq(f.result(), s_index(va, s_lift(f.var(i)))));
    f.ensures(ens);
    let t0 = f.temp(int(USIZE));
    let t1 = f.temp(Ty::Bool);
    let t2 = f.temp(int(USIZE));
    let t3 = f.temp(int(U32));
    let body = vec![
        let_(t0, Rvalue::Len(pl(a))),
        let_(t1, bin(BinOp::Lt, copy(i), copy(t0))),
        if_(
            copy(t1),
            vec![bounds_check(t2, copy(i), pl(a)), let_(t3, Rvalue::Load(pl_index(pl(a), t2))), ret(copy(t3))],
            vec![ret(cint(0, U32))],
        ),
    ];
    pb.add_fn(f.finish(body));
    finish(pb)
}

/// A1 §7: `spec fn sum(s: Seq<u64>) -> int decreases s.len()` in module `ledger`.
pub fn ledger_sum() -> Program {
    let mut pb = ProgramBuilder::new("ledger");
    let id = pb.reserve_spec_fn();
    let mut sf = SpecFnBuilder::new("ledger", "sum", Ty::MathInt);
    let s = sf.param("s", seq(int(U64)));
    let len = s_len(sf.var(s));
    sf.decreases(len.clone());
    let last = s_sub(len.clone(), s_int(1));
    let body = s_if(
        s_eq(len.clone(), s_int(0)),
        s_int(0),
        s_add(
            s_call(id, vec![s_subrange(sf.var(s), s_int(0), last.clone())], Ty::MathInt),
            s_lift(s_index(sf.var(s), last)),
        ),
    );
    pb.define_spec_fn(id, sf.finish(Some(id), body));
    finish(pb)
}

/// A1 §7: `spec fn sorted(a: Seq<u32>) -> bool { forall |i: int, j: int| 0 <= i <= j < a.len()
/// ==> a[i] <= a[j] }` in module `search`, with the chain as a right-nested conjunction.
pub fn search_sorted() -> Program {
    let mut pb = ProgramBuilder::new("search");
    let mut sf = SpecFnBuilder::new("search", "sorted", Ty::Bool);
    let a = sf.param("a", seq(int(U32)));
    let i = sf.binder("i", Ty::MathInt);
    let j = sf.binder("j", Ty::MathInt);
    // `let` bindings of all chain operands, then the right-nested conjunction.
    let ops = [s_int(0), s_bound(&i), s_bound(&j), s_len(sf.var(a))];
    let cb: Vec<Binder> = (0..4).map(|_| sf.binder("chain", Ty::MathInt)).collect();
    let cmp = |k: usize, op: SpecBinOp| s_bin(op, s_bound(&cb[k]), s_bound(&cb[k + 1]));
    let conj = s_and(cmp(0, SpecBinOp::Le), s_and(cmp(1, SpecBinOp::Le), cmp(2, SpecBinOp::Lt)));
    let mut chain = conj;
    for (b, v) in cb.iter().zip(ops).rev() {
        chain = s_let(b.clone(), v, chain);
    }
    let body = s_forall(
        vec![i.clone(), j.clone()],
        s_implies(chain, s_le(s_lift(s_index(sf.var(a), s_bound(&i))), s_lift(s_index(sf.var(a), s_bound(&j))))),
    );
    pb.add_spec_fn(sf.finish(None, body));
    finish(pb)
}

/// A1 §9: `fn f() { assert true; }` and `fn g() uses io { println(); assert true; }`.
pub fn assert_pair() -> Program {
    let mut pb = ProgramBuilder::new("pair");
    let f = FnBuilder::new("main", "f", Ty::Unit).finish(vec![assert_(s_bool(true)), ret_unit()]);
    pb.add_fn(f);
    let println = pb.intrinsic(Intrinsic::Println);
    let mut g = FnBuilder::new("main", "g", Ty::Unit);
    g.uses(Effect::Io);
    pb.add_fn(g.finish(vec![call(None, println, vec![]), assert_(s_bool(true)), ret_unit()]));
    finish(pb)
}

/// Finding 1: `spec fn f(n: int) -> int decreases n { if n <= 0 { 0 } else { let unused =
/// f(n); f(n - 1) } }` — must be rejected when its definitions are elaborated.
pub fn unused_recursive_let() -> Program {
    let mut pb = ProgramBuilder::new("diverge");
    let id = pb.reserve_spec_fn();
    let mut sf = SpecFnBuilder::new("main", "f", Ty::MathInt);
    let n = sf.param("n", Ty::MathInt);
    sf.decreases(sf.var(n));
    let unused = sf.binder("unused", Ty::MathInt);
    let body = s_if(
        s_le(sf.var(n), s_int(0)),
        s_int(0),
        s_let(
            unused,
            s_call(id, vec![sf.var(n)], Ty::MathInt),
            s_call(id, vec![s_sub(sf.var(n), s_int(1))], Ty::MathInt),
        ),
    );
    pb.define_spec_fn(id, sf.finish(Some(id), body));
    finish(pb)
}

/// The same with a descending call in the unused binding: admitted.
pub fn used_recursive_let() -> Program {
    let mut pb = ProgramBuilder::new("converge");
    let id = pb.reserve_spec_fn();
    let mut sf = SpecFnBuilder::new("main", "f", Ty::MathInt);
    let n = sf.param("n", Ty::MathInt);
    sf.decreases(sf.var(n));
    let unused = sf.binder("unused", Ty::MathInt);
    let body = s_if(
        s_le(sf.var(n), s_int(0)),
        s_int(0),
        s_let(
            unused.clone(),
            s_call(id, vec![s_sub(sf.var(n), s_int(1))], Ty::MathInt),
            s_add(s_bound(&unused), s_call(id, vec![s_sub(sf.var(n), s_int(1))], Ty::MathInt)),
        ),
    );
    pb.define_spec_fn(id, sf.finish(Some(id), body));
    finish(pb)
}

/// A function `main::op` with the given parameters, return type and body; plus `main`.
pub fn one_fn(params: &[(&str, Ty, ParamMode)], ret: Ty, build: impl FnOnce(&mut FnBuilder, &[LocalId]) -> Block) -> Program {
    let mut pb = ProgramBuilder::new("one");
    let mut f = FnBuilder::new("main", "op", ret);
    let ids: Vec<LocalId> = params.iter().map(|(n, t, m)| f.param(n, t.clone(), *m)).collect();
    let body = build(&mut f, &ids);
    pb.add_fn(f.finish(body));
    finish(pb)
}

/// Round 5: `spec fn f(n: int) -> int decreases n { if n <= 0 { 0 } else { match f(n) { _ =>
/// f(n - 1) } } }` — its `termination` goal for `f(n)` (`n < n`) must stay open.
pub fn wildcard_match_self_call() -> Program {
    let mut pb = ProgramBuilder::new("diverge2");
    let id = pb.reserve_spec_fn();
    let mut sf = SpecFnBuilder::new("main", "f", Ty::MathInt);
    let n = sf.param("n", Ty::MathInt);
    sf.decreases(sf.var(n));
    let body = s_if(
        s_le(sf.var(n), s_int(0)),
        s_int(0),
        s_match(
            s_call(id, vec![sf.var(n)], Ty::MathInt),
            vec![(SpecPattern::Wildcard, s_call(id, vec![s_sub(sf.var(n), s_int(1))], Ty::MathInt))],
        ),
    );
    pb.define_spec_fn(id, sf.finish(Some(id), body));
    finish(pb)
}

/// A recursive spec function with a bounded existential, a short-circuit `&&` and a
/// typed quantifier over a refined-free word type:
/// `spec fn g(n: nat) -> bool decreases n { n > 0 && exists |i in 0..n| g(i) }`.
pub fn guarded_recursion() -> Program {
    let mut pb = ProgramBuilder::new("guarded");
    let id = pb.reserve_spec_fn();
    let mut sf = SpecFnBuilder::new("main", "g", Ty::Bool);
    let n = sf.param("n", Ty::MathNat);
    sf.decreases(s_lift(sf.var(n)));
    let hi = s_lift(sf.var(n));
    let i = sf.range_binder("i", s_int(0), hi);
    let body = s_and(
        s_gt(s_lift(sf.var(n)), s_int(0)),
        s_exists(vec![i.clone()], s_call(id, vec![s_coerce(s_bound(&i), Ty::MathNat)], Ty::Bool)),
    );
    pb.define_spec_fn(id, sf.finish(Some(id), body));
    finish(pb)
}

// ---------------------------------------------------------------------------------------------
// Mutants: each must leave the corresponding goal unprovable.

fn local_named(f: &Func, name: &str) -> LocalId {
    let i = f
        .locals
        .iter()
        .position(|d| matches!(&d.origin, LocalOrigin::Source { name: n, shadow: 0 } if n == name))
        .unwrap_or_else(|| panic!("no local `{name}`"));
    LocalId(i as u32)
}

fn walk_mut(b: &mut [Stmt], f: &mut dyn FnMut(&mut Stmt)) {
    for s in b {
        f(s);
        match &mut s.kind {
            StmtKind::If { then_block, else_block, .. } => {
                walk_mut(then_block, f);
                walk_mut(else_block, f);
            }
            StmtKind::Switch { arms, .. } => arms.iter_mut().for_each(|a| walk_mut(&mut a.body, f)),
            StmtKind::While { head, body, .. } => {
                walk_mut(head, f);
                walk_mut(body, f);
            }
            _ => {}
        }
    }
}

/// Binary search with `lo = mid` instead of `lo = mid + 1`: the loop's `termination` goal
/// must be unprovable (on `[5]` searching for 7 the interval `[0, 1)` does not shrink).
pub fn binary_search_lo_mid() -> Program {
    let mut p = makoto_validate::samples::binary_search();
    let fid = find_fn(&p, "main", "binary_search").unwrap();
    let f = &mut p.fns[fid.index()];
    let (lo, mid) = (local_named(f, "lo"), local_named(f, "mid"));
    let mut done = 0;
    walk_mut(f.body.as_mut().unwrap(), &mut |s| {
        if let StmtKind::Assign { place, src } = &mut s.kind {
            if place.local == lo && place.proj.is_empty() && matches!(src, Operand::Copy(l) if *l != lo) {
                *src = Operand::Copy(mid);
                done += 1;
            }
        }
    });
    assert_eq!(done, 1);
    checked(p)
}

/// `fn first(a: &[u32]) -> u32 { a[0] }`: its `bounds` goal fails on the empty slice.
pub fn unchecked_first() -> Program {
    one_fn(&[("a", slice(int(U32)), ParamMode::Ref)], int(U32), |f, ps| {
        let (c, r) = (f.temp(int(USIZE)), f.temp(int(U32)));
        vec![bounds_check(c, cint(0, USIZE), pl(ps[0])), let_(r, Rvalue::Load(pl_index(pl(ps[0]), c))), ret(copy(r))]
    })
}

/// `fn never() ensures false { }` — the unit fall-through is an explicit `return`, whose
/// postcondition `False` has no hypotheses.
pub fn implicit_return_ensures_false() -> Program {
    let mut pb = ProgramBuilder::new("mutant");
    let mut f = FnBuilder::new("main", "never", Ty::Unit);
    f.ensures(s_bool(false));
    pb.add_fn(f.finish(vec![ret_unit()]));
    finish(pb)
}

/// A loop whose head resets the measure variable after reading the condition:
/// `let mut i = 0; while { let c = i < 10; i = 0; c } invariant i <= 10 decreases 10 - i
/// { i = i + 1; }` — it never terminates, and its `termination` goal (measured before the
/// head) is unprovable.
pub fn head_mutates_measure() -> Program {
    one_fn(&[], Ty::Unit, |f, _| {
        let i = f.local_mut("i", int(U32));
        let c = f.temp(Ty::Bool);
        let n = f.temp(int(U32));
        let inv = s_le(s_lift(f.var(i)), s_int(10));
        let measure = s_sub(s_int(10), s_lift(f.var(i)));
        vec![
            let_(i, use_(cint(0, U32))),
            while_(
                vec![let_(c, bin(BinOp::Lt, copy(i), cint(10, U32))), assign(pl(i), cint(0, U32))],
                copy(c),
                vec![inv],
                vec![measure],
                vec![let_(n, bin(BinOp::Add, copy(i), cint(1, U32))), assign(pl(i), copy(n))],
            ),
            ret_unit(),
        ]
    })
}

/// `fn f(n: u64) -> u64 ensures false decreases n { if n == 0 { return 0; } let r = f(n);
/// return r; }` — the callee's (false) postcondition must not be available to its own descent.
pub fn post_used_for_descent() -> Program {
    let mut pb = ProgramBuilder::new("mutant");
    let id = pb.reserve_fn();
    let mut f = FnBuilder::new("main", "f", int(U64));
    let n = f.param("n", int(U64), ParamMode::Value);
    f.ensures(s_bool(false));
    f.decreases(s_lift(f.var(n)));
    let (c, r) = (f.temp(Ty::Bool), f.temp(int(U64)));
    pb.define_fn(
        id,
        f.finish(vec![
            let_(c, bin(BinOp::Eq, copy(n), cint(0, U64))),
            if_(copy(c), vec![ret(cint(0, U64))], vec![]),
            call(Some(r), id, vec![Arg::Value(copy(n))]),
            ret(copy(r)),
        ]),
    );
    finish(pb)
}

/// `type Small = u8 where self < 10; fn set(x: &mut Small) { *x = 20; }` — the coercion of
/// the stored value owes `20 < 10`.
pub fn refined_write_through_mut() -> Program {
    let mut pb = ProgramBuilder::new("mutant");
    let small = pb.add_refine("main", "Small", int(U8), s_lt(s_lift(s_self(int(U8))), s_int(10)));
    let mut f = FnBuilder::new("main", "set", Ty::Unit);
    let x = f.param("x", Ty::Refined(small), ParamMode::RefMut);
    f.ensures_from(s_lt(s_lift(f.var(x)), s_int(10)), ClauseOrigin::Refinement);
    let t = f.temp(Ty::Refined(small));
    pb.add_fn(f.finish(vec![let_(t, Rvalue::Coerce(cint(20, U8))), assign(pl(x), copy(t)), ret_unit()]));
    finish(pb)
}

/// The same write without the coercion: not valid Core.
pub fn refined_write_without_coercion() -> Program {
    let mut pb = ProgramBuilder::new("mutant");
    let small = pb.add_refine("main", "Small", int(U8), s_lt(s_lift(s_self(int(U8))), s_int(10)));
    let mut f = FnBuilder::new("main", "set", Ty::Unit);
    let x = f.param("x", Ty::Refined(small), ParamMode::RefMut);
    pb.add_fn(f.finish(vec![assign(pl(x), cint(20, U8)), ret_unit()]));
    let main = FnBuilder::new("main", "main", Ty::Unit).finish(vec![ret_unit()]);
    let id = pb.add_fn(main);
    pb.set_entry(id);
    pb.finish()
}

/// `assert exists |x: nat| x + 1 == 0;` — the binder ranges over `nat`, so the witness
/// `-1` is not available.
pub fn exists_nat_minus_one() -> Program {
    one_fn(&[], Ty::Unit, |f, _| {
        let x = f.binder("x", Ty::MathNat);
        let prop = s_exists(vec![x.clone()], s_eq(s_add(s_lift(s_bound(&x)), s_int(1)), s_int(0)));
        vec![assert_(prop), ret_unit()]
    })
}

/// `fn q() -> i32 ensures result == want { let t = -7 / 3; t }` (executable, truncating).
pub fn signed_division(want: i128) -> Program {
    let mut pb = ProgramBuilder::new("divide");
    let mut f = FnBuilder::new("main", "q", int(I32));
    f.ensures(s_eq(s_lift(f.result()), s_int(want)));
    let t = f.temp(int(I32));
    pb.add_fn(f.finish(vec![let_(t, bin(BinOp::Div, cint(-7, I32), cint(3, I32))), ret(copy(t))]));
    finish(pb)
}

/// Finding 8: a lemma `L(x: int) requires forall |i: int| x == i` called inside
/// `assert forall |i: int| true by { L(i) }` — the callee's `i` and the caller's `i` are
/// both binder 0 named `i`.
pub fn cross_item_capture() -> Program {
    let mut pb = ProgramBuilder::new("capture");
    let mut l = LemmaBuilder::new("main", "l");
    let x = l.param("x", Ty::MathInt);
    let i = l.binder("i", Ty::MathInt);
    l.requires(s_forall(vec![i.clone()], s_eq(l.var(x), s_bound(&i))));
    let lid = pb.add_lemma(l.finish(None));
    let mut f = FnBuilder::new("main", "op", Ty::Unit);
    let i = f.binder("i", Ty::MathInt);
    let call = step(GhostKind::LemmaCall { lemma: lid, args: vec![s_bound(&i)] });
    pb.add_fn(f.finish(vec![
        ghost(GhostKind::AssertForall { binders: vec![i], guard: None, prop: s_bool(true), steps: vec![call] }),
        ret_unit(),
    ]));
    finish(pb)
}

/// `fn keep(a: &mut [u8]) ensures forall |i in 0..a.len()| a[i] == old(a)[i] { }` — the
/// definedness of `old(a)[i]` needs the final referent's length equal to its entry length.
pub fn keep_slice() -> Program {
    let mut pb = ProgramBuilder::new("keep");
    let mut f = FnBuilder::new("main", "keep", Ty::Unit);
    let a = f.param("a", slice(int(U8)), ParamMode::RefMut);
    let va = s_view(f.var(a));
    let i = f.range_binder("i", s_int(0), s_len(va.clone()));
    f.ensures(s_forall(
        vec![i.clone()],
        s_eq(s_index(va.clone(), s_bound(&i)), s_index(s_old(va), s_bound(&i))),
    ));
    pb.add_fn(f.finish(vec![ret_unit()]));
    finish(pb)
}

/// A loop writing through a `&mut [u8]` with a postcondition reading `old(a)[i]` and no
/// length invariant:
///
/// ```text
/// fn touch(a: &mut [u8]) ensures forall |k in 0..a.len()| a[k] == old(a)[k] {
///     let mut i: usize = 0;
///     while i < a.len()
///         invariant i <= a.len()
///         invariant forall |k in 0..a.len()| a[k] == old(a)[k]
///         decreases a.len() - i
///     { let x = a[i]; a[i] = x; i = i + 1; }
/// }
/// ```
pub fn touch_slice() -> Program {
    let mut pb = ProgramBuilder::new("touch");
    let mut f = FnBuilder::new("main", "touch", Ty::Unit);
    let a = f.param("a", slice(int(U8)), ParamMode::RefMut);
    let va = s_view(f.var(a));
    let k = f.range_binder("k", s_int(0), s_len(va.clone()));
    let same = |k: &Binder| s_eq(s_index(va.clone(), s_bound(k)), s_index(s_old(va.clone()), s_bound(k)));
    f.ensures(s_forall(vec![k.clone()], same(&k)));
    let i = f.local_mut("i", int(USIZE));
    let n = f.temp(int(USIZE));
    let c = f.temp(Ty::Bool);
    let ci = f.temp(int(USIZE));
    let x = f.local("x", int(U8));
    let j = f.temp(int(USIZE));
    let k2 = f.range_binder("k", s_int(0), s_len(va.clone()));
    let inv1 = s_le(s_lift(f.var(i)), s_len(va.clone()));
    let inv2 = s_forall(vec![k2.clone()], same(&k2));
    let measure = s_sub(s_len(va.clone()), s_lift(f.var(i)));
    pb.add_fn(f.finish(vec![
        let_(i, use_(cint(0, USIZE))),
        while_(
            vec![let_(n, Rvalue::Len(pl(a))), let_(c, bin(BinOp::Lt, copy(i), copy(n)))],
            copy(c),
            vec![inv1, inv2],
            vec![measure],
            vec![
                bounds_check(ci, copy(i), pl(a)),
                let_(x, Rvalue::Load(pl_index(pl(a), ci))),
                assign(pl_index(pl(a), ci), copy(x)),
                let_(j, bin(BinOp::Add, copy(i), cint(1, USIZE))),
                assign(pl(i), copy(j)),
            ],
        ),
        ret_unit(),
    ]));
    finish(pb)
}
