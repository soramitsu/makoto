//! [0.2] Execution of the 0.2 Core profile (ch. 03 §6.4, ch. 05 §11.8) on hand-built Core.
//!
//! The validator of this branch refuses every 0.2 node, so these programs run on an
//! interpreter that skips validation ([`Interpreter::unvalidated`]).

use crate::*;
use makoto_base::Span;
use makoto_validate::build::{cast, *};
use num_bigint::BigInt;

const U8: IntTy = IntTy::U8;
const U32: IntTy = IntTy::U32;
const U64: IntTy = IntTy::U64;
const USIZE: IntTy = IntTy::Usize;

fn int(t: IntTy) -> Ty {
    Ty::Int(t)
}

fn st(kind: StmtKind) -> Stmt {
    Stmt { kind, site: Site(0), span: Span::DUMMY }
}

fn place(l: LocalId, proj: Vec<Proj>) -> Place {
    Place { local: l, proj }
}

fn drop_(l: LocalId) -> Stmt {
    st(StmtKind::Drop { place: pl(l) })
}

/// The record of one instantiation of a polymorphic intrinsic (no contract).
fn record(i: Intrinsic, name: &str, sig: IntrinsicSig) -> Func {
    let mut locals = Vec::new();
    let mut params = Vec::new();
    for (k, prm) in sig.params.iter().enumerate() {
        locals.push(LocalDecl {
            origin: LocalOrigin::Source { name: prm.name.into(), shadow: 0 },
            ty: prm.ty.clone(),
            ghost: false,
            mutable: false,
            span: Span::DUMMY,
        });
        params.push(Param { local: LocalId(k as u32), mode: prm.mode });
    }
    Func {
        name: QName::new(INTRINSIC_MODULE, name),
        public: true,
        test: false,
        inline_always: false,
        clear_registers: false,
        contract_cases: Vec::new(),
        params,
        ret: sig.ret,
        locals,
        requires: Vec::new(),
        ensures: Vec::new(),
        decreases: Vec::new(),
        effects: Vec::new(),
        body: None,
        intrinsic: Some(i),
        trait_contract: None,
        partial: false,
        span: Span::DUMMY,
    }
}

fn heap(b: &mut ProgramBuilder, op: HeapOp, t: Ty) -> FnId {
    b.add_fn(record(Intrinsic::Heap(op), op.name(), op.signature(&[t]).unwrap()))
}

fn sync(b: &mut ProgramBuilder, op: SyncOp, args: &[Ty]) -> FnId {
    b.add_fn(record(Intrinsic::Sync(op), op.name(), op.signature(args).unwrap()))
}

fn host(b: &mut ProgramBuilder, op: HostOp) -> FnId {
    b.add_fn(intrinsic_func(Intrinsic::Host(op)))
}

/// `print_uint(v as u64)`.
fn print_u64(f: &mut FnBuilder, v: Operand) -> Vec<Stmt> {
    let x = f.temp(int(U64));
    vec![let_(x, cast(v, U64)), call(None, intrinsic_id(Intrinsic::PrintUint), vec![Arg::Value(copy(x))])]
}

fn entry_run(p: &Program, options: RunOptions) -> Run {
    let interp = Interpreter::unvalidated(p).with_run_options(options);
    interp.run_entry(&mut std::io::sink()).unwrap().run
}

fn output(r: &Run) -> String {
    String::from_utf8(r.output.clone()).unwrap()
}

fn big(s: &str, t: IntTy) -> Value {
    Value::int_big(s.parse::<BigInt>().unwrap(), t)
}

#[test]
fn wide_integers_compute_exactly_and_fault_by_class() {
    let mut b = ProgramBuilder::new("wide");
    let binary = |op: BinOp, t: IntTy, name: &str| {
        let mut f = FnBuilder::new("main", name, int(t));
        let x = f.param("a", int(t), ParamMode::Value);
        let y = f.param("b", int(t), ParamMode::Value);
        let r = f.temp(int(t));
        f.finish(vec![let_(r, bin(op, copy(x), copy(y))), ret(copy(r))])
    };
    let add = b.add_fn(binary(BinOp::Add, IntTy::U128, "add"));
    let mul = b.add_fn(binary(BinOp::Mul, IntTy::U128, "mul"));
    let div = b.add_fn(binary(BinOp::Div, IntTy::I128, "div"));
    let shr = b.add_fn(binary(BinOp::Shr, IntTy::I128, "shr"));
    let xor = b.add_fn(binary(BinOp::BitXor, IntTy::U128, "xor"));
    let narrow = {
        let mut f = FnBuilder::new("main", "narrow", int(U64));
        let x = f.param("a", int(IntTy::U128), ParamMode::Value);
        let r = f.temp(int(U64));
        b.add_fn(f.finish(vec![let_(r, cast(copy(x), U64)), ret(copy(r))]))
    };
    let p = b.finish();
    let i = Interpreter::unvalidated(&p);
    let run = |f: FnId, args: &[Value]| i.run_function(f, args, &[], &mut std::io::sink()).unwrap().outcome;
    let two127 = "170141183460469231731687303715884105728";
    let max = "340282366920938463463374607431768211455";
    let class = |o: Outcome| match o {
        Outcome::Fault(f) => f.class,
        other => panic!("expected a fault, got {other:?}"),
    };
    assert_eq!(run(add, &[big(two127, IntTy::U128), Value::int(5, IntTy::U128)]), Outcome::Returned(big("170141183460469231731687303715884105733", IntTy::U128)));
    assert_eq!(class(run(add, &[big(max, IntTy::U128), Value::int(1, IntTy::U128)])), FaultClass::Overflow);
    let two64 = Value::int(1 << 64, IntTy::U128);
    assert_eq!(class(run(mul, &[two64.clone(), two64.clone()])), FaultClass::Overflow);
    assert_eq!(run(mul, &[Value::int(1 << 63, IntTy::U128), two64]), Outcome::Returned(big(two127, IntTy::U128)));
    assert_eq!(class(run(div, &[Value::int(i128::MIN, IntTy::I128), Value::int(-1, IntTy::I128)])), FaultClass::DivZero);
    assert_eq!(run(shr, &[Value::int(-5, IntTy::I128), Value::int(1, IntTy::I128)]), Outcome::Returned(Value::int(-3, IntTy::I128)));
    assert_eq!(class(run(shr, &[Value::int(1, IntTy::I128), Value::int(128, IntTy::I128)])), FaultClass::Shift);
    assert_eq!(run(xor, &[big(max, IntTy::U128), Value::int(1, IntTy::U128)]), Outcome::Returned(big("340282366920938463463374607431768211454", IntTy::U128)));
    assert_eq!(class(run(narrow, &[Value::int(1 << 64, IntTy::U128)])), FaultClass::Overflow);
    assert_eq!(run(narrow, &[Value::int(7, IntTy::U128)]), Outcome::Returned(Value::int(7, U64)));
}

#[test]
fn payload_enums_switch_tag_check_and_project() {
    let mut b = ProgramBuilder::new("enums");
    let shape = b.add_enum("main", "Shape", &["Empty", "Pair"]);
    let sty = Ty::Enum(shape);
    let make = {
        let mut f = FnBuilder::new("main", "make", sty.clone());
        let a = f.param("a", int(U32), ParamMode::Value);
        let r = f.temp(sty.clone());
        b.add_fn(f.finish(vec![let_(r, Rvalue::Variant { ty: shape, index: 1, fields: vec![copy(a), cint(3, U32)] }), ret(mov(r))]))
    };
    let area = {
        let mut f = FnBuilder::new("main", "area", int(U32));
        let s = f.param("s", sty.clone(), ParamMode::Value);
        let (x, y, r) = (f.local("x", int(U32)), f.local("y", int(U32)), f.temp(int(U32)));
        b.add_fn(f.finish(vec![switch(
            mov(s),
            vec![
                (Pattern::Bind { variant: 1, binds: vec![Some(x), Some(y)] }, vec![let_(r, bin(BinOp::Mul, copy(x), copy(y))), ret(copy(r))]),
                (Pattern::Variant(0), vec![ret(cint(0, U32))]),
            ],
        )]))
    };
    let second = {
        let mut f = FnBuilder::new("main", "second", int(U32));
        let s = f.param("s", sty.clone(), ParamMode::Value);
        let (t, k) = (f.temp(int(U32)), f.temp(int(U32)));
        b.add_fn(f.finish(vec![
            st(StmtKind::VariantCheck { place: pl(s), variant: 1 }),
            let_(t, Rvalue::Load(place(s, vec![Proj::Variant(1), Proj::Field(1)]))),
            let_(k, Rvalue::Tag(pl(s))),
            let_(t, bin(BinOp::Add, copy(t), copy(k))),
            ret(copy(t)),
        ]))
    };
    let mut p = b.finish();
    if let TypeDef::Enum(e) = &mut p.types[shape.index()] {
        e.payloads = vec![vec![], vec![int(U32), int(U32)]];
    }
    let i = Interpreter::unvalidated(&p);
    let run = |f: FnId, args: &[Value]| i.run_function(f, args, &[], &mut std::io::sink()).unwrap().outcome;
    let pair = Value::Variant(shape, 1, vec![Value::int(4, U32), Value::int(3, U32)]);
    assert_eq!(run(make, &[Value::int(4, U32)]), Outcome::Returned(pair.clone()));
    assert_eq!(run(area, &[pair.clone()]), Outcome::Returned(Value::int(12, U32)));
    assert_eq!(run(area, &[Value::Enum(shape, 0)]), Outcome::Returned(Value::int(0, U32)));
    assert_eq!(run(second, &[pair]), Outcome::Returned(Value::int(4, U32)));
    match run(second, &[Value::Enum(shape, 0)]) {
        Outcome::Fault(f) => {
            assert_eq!(f.class, FaultClass::Variant);
            assert_eq!(f.class.exit_status(), 106);
            assert!(f.id().ends_with(".variant.1"), "{}", f.id());
        }
        other => panic!("{other:?}"),
    }
}

#[test]
fn break_and_continue_leave_or_restart_the_named_loop() {
    let mut b = ProgramBuilder::new("loops");
    let sum = {
        let mut f = FnBuilder::new("main", "sum", int(U32));
        let (i, s) = (f.local_mut("i", int(U32)), f.local_mut("s", int(U32)));
        let (c, e3, e6) = (f.temp(Ty::Bool), f.temp(Ty::Bool), f.temp(Ty::Bool));
        let (t, t2) = (f.temp(int(U32)), f.temp(int(U32)));
        b.add_fn(f.finish(vec![
            let_(i, use_(cint(0, U32))),
            let_(s, use_(cint(0, U32))),
            while_(
                vec![let_(c, bin(BinOp::Lt, copy(i), cint(10, U32)))],
                copy(c),
                vec![],
                vec![],
                vec![
                    let_(t, bin(BinOp::Add, copy(i), cint(1, U32))),
                    assign(pl(i), copy(t)),
                    let_(e3, bin(BinOp::Eq, copy(i), cint(3, U32))),
                    if_(copy(e3), vec![st(StmtKind::Continue { depth: 0 })], vec![]),
                    let_(e6, bin(BinOp::Eq, copy(i), cint(6, U32))),
                    if_(copy(e6), vec![st(StmtKind::Break { depth: 0 })], vec![]),
                    let_(t2, bin(BinOp::Add, copy(s), copy(i))),
                    assign(pl(s), copy(t2)),
                ],
            ),
            ret(copy(s)),
        ]))
    };
    let nested = {
        let f = FnBuilder::new("main", "nested", int(U32));
        b.add_fn(f.finish(vec![
            while_(vec![], cbool(true), vec![], vec![], vec![while_(vec![], cbool(true), vec![], vec![], vec![st(StmtKind::Break { depth: 1 })])]),
            ret(cint(7, U32)),
        ]))
    };
    let p = b.finish();
    let i = Interpreter::unvalidated(&p);
    let r = i.run_function(sum, &[], &[], &mut std::io::sink()).unwrap();
    assert_eq!(r.outcome, Outcome::Returned(Value::int(12, U32)));
    let r = i.run_function(nested, &[], &[], &mut std::io::sink()).unwrap();
    assert_eq!(r.outcome, Outcome::Returned(Value::int(7, U32)));
}

/// `main`: reserve 3 bytes, push 7 and 9, print capacity, length and the popped element.
fn vec_program(drop_at_end: bool, reserve: bool) -> Program {
    let mut b = ProgramBuilder::new("vecs");
    let vt = Ty::Vec(Box::new(int(U8)));
    let new = heap(&mut b, HeapOp::VecNew, int(U8));
    let try_reserve = heap(&mut b, HeapOp::VecTryReserve, int(U8));
    let push = heap(&mut b, HeapOp::VecPush, int(U8));
    let pop = heap(&mut b, HeapOp::VecPop, int(U8));
    let capacity = heap(&mut b, HeapOp::VecCapacity, int(U8));
    let mut f = FnBuilder::new("main", "main", Ty::Unit);
    let v = f.local_mut("v", vt.clone());
    let r = f.temp(Ty::Bool);
    let (c, n) = (f.temp(int(USIZE)), f.temp(int(USIZE)));
    let o = f.temp(Ty::Option(Box::new(int(U8))));
    let x = f.local("x", int(U8));
    let mut rest = vec![
        call(None, push, vec![Arg::Mut(pl(v)), Arg::Value(cint(7, U8))]),
        call(None, push, vec![Arg::Mut(pl(v)), Arg::Value(cint(9, U8))]),
        call(Some(c), capacity, vec![Arg::Shared(pl(v))]),
    ];
    rest.extend(print_u64(&mut f, copy(c)));
    rest.push(let_(n, Rvalue::Len(pl(v))));
    rest.extend(print_u64(&mut f, copy(n)));
    rest.push(call(Some(o), pop, vec![Arg::Mut(pl(v))]));
    let popped = print_u64(&mut f, copy(x));
    rest.push(switch(mov(o), vec![(Pattern::Some(Some(x)), popped), (Pattern::None, vec![])]));
    if drop_at_end {
        rest.push(drop_(v));
    }
    rest.push(ret_unit());
    let mut body = vec![call(Some(v), new, vec![])];
    if reserve {
        body.push(call(Some(r), try_reserve, vec![Arg::Mut(pl(v)), Arg::Value(cint(3, USIZE))]));
    } else {
        body.push(let_(r, use_(cbool(true))));
    }
    body.push(call(None, intrinsic_id(Intrinsic::PrintBool), vec![Arg::Value(copy(r))]));
    body.push(if_(copy(r), rest, vec![drop_(v), ret_unit()]));
    let main = b.add_fn(f.finish(body));
    b.set_entry(main);
    b.finish()
}

#[test]
fn vec_intrinsics_and_the_allocation_oracle() {
    let p = vec_program(true, true);
    let r = entry_run(&p, RunOptions::default());
    assert_eq!(r.outcome, Outcome::Returned(Value::Unit));
    assert_eq!(output(&r), "true329");
    assert_eq!(r.allocations, 1);
    assert!(r.conformance.is_empty(), "{:?}", r.conformance);
    // Allocation 0 fails: the reserve returns false and the program takes its other branch.
    let r = entry_run(&p, RunOptions { alloc_failure: AllocFailure::At(0), ..RunOptions::default() });
    assert_eq!(r.outcome, Outcome::Returned(Value::Unit));
    assert_eq!(output(&r), "false");
    assert_eq!(r.allocations, 1);
    let r = entry_run(&p, RunOptions { alloc_failure: AllocFailure::At(1), ..RunOptions::default() });
    assert_eq!(output(&r), "true329");
    // A missing `Drop` leaves heap storage behind at `Return`: a conformance violation.
    let r = entry_run(&vec_program(false, true), RunOptions::default());
    assert_eq!(output(&r), "true329");
    assert_eq!(r.conformance.len(), 1, "{:?}", r.conformance);
    assert!(r.conformance[0].reason.contains("heap storage"), "{:?}", r.conformance);
    // `vec_push` outside its precondition `len < cap`.
    let r = entry_run(&vec_program(true, false), RunOptions::default());
    assert!(matches!(&r.outcome, Outcome::Inconclusive(m) if m.contains("vec_push")), "{:?}", r.outcome);
}

#[test]
fn box_and_shared_payloads() {
    let mut b = ProgramBuilder::new("boxes");
    let u = int(U32);
    let box_new = heap(&mut b, HeapOp::BoxTryNew, u.clone());
    let shared_new = heap(&mut b, HeapOp::SharedTryNew, u.clone());
    let shared_clone = heap(&mut b, HeapOp::SharedClone, u.clone());
    let boxes = {
        let mut f = FnBuilder::new("main", "boxes", u.clone());
        let o = f.temp(Ty::Option(Box::new(Ty::Box(Box::new(u.clone())))));
        let bx = f.local_mut("bx", Ty::Box(Box::new(u.clone())));
        let (a, y, z) = (f.temp(u.clone()), f.temp(u.clone()), f.temp(u.clone()));
        b.add_fn(f.finish(vec![
            call(Some(o), box_new, vec![Arg::Value(cint(5, U32))]),
            switch(
                mov(o),
                vec![
                    (
                        Pattern::Some(Some(bx)),
                        vec![
                            let_(a, Rvalue::Load(place(bx, vec![Proj::Deref]))),
                            assign(place(bx, vec![Proj::Deref]), cint(6, U32)),
                            let_(y, Rvalue::Unbox(mov(bx))),
                            let_(z, bin(BinOp::Add, copy(a), copy(y))),
                            ret(copy(z)),
                        ],
                    ),
                    (Pattern::None, vec![ret(cint(0, U32))]),
                ],
            ),
        ]))
    };
    let shared = {
        let mut f = FnBuilder::new("main", "shared", u.clone());
        let st_ = Ty::Shared(Box::new(u.clone()));
        let o = f.temp(Ty::Option(Box::new(st_.clone())));
        let (s, c) = (f.local("s", st_.clone()), f.local("c", st_.clone()));
        let a = f.temp(u.clone());
        b.add_fn(f.finish(vec![
            call(Some(o), shared_new, vec![Arg::Value(cint(8, U32))]),
            switch(
                mov(o),
                vec![
                    (
                        Pattern::Some(Some(s)),
                        vec![
                            call(Some(c), shared_clone, vec![Arg::Shared(pl(s))]),
                            drop_(s),
                            let_(a, Rvalue::Load(place(c, vec![Proj::Deref]))),
                            drop_(c),
                            ret(copy(a)),
                        ],
                    ),
                    (Pattern::None, vec![ret(cint(0, U32))]),
                ],
            ),
        ]))
    };
    let p = b.finish();
    let run = |f: FnId, failure: AllocFailure| {
        Interpreter::unvalidated(&p)
            .with_alloc_failure(failure)
            .run_function(f, &[], &[], &mut std::io::sink())
            .unwrap()
    };
    let r = run(boxes, AllocFailure::Never);
    assert_eq!(r.outcome, Outcome::Returned(Value::int(11, U32)));
    assert!(r.conformance.is_empty(), "{:?}", r.conformance);
    assert_eq!(run(boxes, AllocFailure::At(0)).outcome, Outcome::Returned(Value::int(0, U32)));
    let r = run(shared, AllocFailure::Never);
    assert_eq!(r.outcome, Outcome::Returned(Value::int(8, U32)));
    assert!(r.conformance.is_empty(), "{:?}", r.conformance);
    assert_eq!(r.allocations, 1);
}

/// Two workers print their argument, yield, print it again and return twice it; `main`
/// joins both and prints the sum.
fn tasks_program() -> Program {
    let mut b = ProgramBuilder::new("tasks");
    let u = int(U64);
    let yield_ = sync(&mut b, SyncOp::TaskYield, &[]);
    let join = sync(&mut b, SyncOp::TaskJoin, &[u.clone()]);
    let pu = intrinsic_id(Intrinsic::PrintUint);
    let worker = {
        let mut f = FnBuilder::new("main", "worker", u.clone());
        let n = f.param("n", u.clone(), ParamMode::Value);
        let r = f.temp(u.clone());
        b.add_fn(f.finish(vec![
            call(None, pu, vec![Arg::Value(copy(n))]),
            call(None, yield_, vec![]),
            call(None, pu, vec![Arg::Value(copy(n))]),
            let_(r, bin(BinOp::Mul, copy(n), cint(2, U64))),
            ret(copy(r)),
        ]))
    };
    let mut f = FnBuilder::new("main", "main", Ty::Unit);
    let tt = Ty::Task(Box::new(u.clone()));
    let (o1, o2) = (f.temp(Ty::Option(Box::new(tt.clone()))), f.temp(Ty::Option(Box::new(tt.clone()))));
    let (t1, t2) = (f.local("t1", tt.clone()), f.local("t2", tt.clone()));
    let (a, c, s) = (f.temp(u.clone()), f.temp(u.clone()), f.temp(u.clone()));
    let main = b.add_fn(f.finish(vec![
        st(StmtKind::Spawn { dst: o1, callee: worker, args: vec![cint(1, U64)] }),
        st(StmtKind::Spawn { dst: o2, callee: worker, args: vec![cint(2, U64)] }),
        switch(
            mov(o1),
            vec![
                (
                    Pattern::Some(Some(t1)),
                    vec![switch(
                        mov(o2),
                        vec![
                            (
                                Pattern::Some(Some(t2)),
                                vec![
                                    call(Some(a), join, vec![Arg::Value(mov(t1))]),
                                    call(Some(c), join, vec![Arg::Value(mov(t2))]),
                                    let_(s, bin(BinOp::Add, copy(a), copy(c))),
                                    call(None, pu, vec![Arg::Value(copy(s))]),
                                    ret_unit(),
                                ],
                            ),
                            (Pattern::None, vec![unreachable()]),
                        ],
                    )],
                ),
                (Pattern::None, vec![unreachable()]),
            ],
        ),
    ]));
    b.set_entry(main);
    b.finish()
}

#[test]
fn tasks_interleave_by_seed_and_join_deterministically() {
    let p = tasks_program();
    let mut seen = std::collections::BTreeSet::new();
    for seed in 0..16 {
        let options = RunOptions { sched_seed: seed, ..RunOptions::default() };
        let r = entry_run(&p, options.clone());
        assert_eq!(r.outcome, Outcome::Returned(Value::Unit), "seed {seed}");
        assert!(r.conformance.is_empty(), "seed {seed}: {:?}", r.conformance);
        assert_eq!(r.tasks_spawned, 2);
        assert_eq!(r.allocations, 2, "each Spawn is an allocation");
        let out = output(&r);
        assert!(out.ends_with('6'), "seed {seed}: {out}");
        let mut digits: Vec<char> = out[..4].chars().collect();
        digits.sort();
        assert_eq!(digits, ['1', '1', '2', '2'], "seed {seed}: {out}");
        assert_eq!(output(&entry_run(&p, options)), out, "seed {seed} is not deterministic");
        seen.insert(out);
    }
    assert!(seen.len() >= 2, "every seed gave the same interleaving: {seen:?}");
    // A refused spawn yields `None`; this program then reaches `Unreachable`.
    let r = entry_run(&p, RunOptions { alloc_failure: AllocFailure::At(1), ..RunOptions::default() });
    assert!(matches!(&r.outcome, Outcome::Fault(f) if f.class == FaultClass::Unreachable), "{:?}", r.outcome);
}

#[test]
fn mutexes_serialise_lock_bodies_across_tasks_under_every_seed() {
    let mut b = ProgramBuilder::new("locks");
    let u = int(U64);
    let mt = Ty::Mutex(Box::new(u.clone()));
    let st_ = Ty::Shared(Box::new(mt.clone()));
    let mutex_new = sync(&mut b, SyncOp::MutexNew, &[u.clone()]);
    let shared_new = heap(&mut b, HeapOp::SharedTryNew, mt.clone());
    let shared_clone = heap(&mut b, HeapOp::SharedClone, mt.clone());
    let join = sync(&mut b, SyncOp::TaskJoin, &[Ty::Unit]);
    let add = {
        let mut f = FnBuilder::new("main", "add", Ty::Unit);
        let c = f.param("c", u.clone(), ParamMode::RefMut);
        let k = f.param("k", u.clone(), ParamMode::Value);
        let t = f.temp(u.clone());
        b.add_fn(f.finish(vec![let_(t, bin(BinOp::Add, copy(c), copy(k))), assign(pl(c), copy(t)), ret_unit()]))
    };
    let get = {
        let mut f = FnBuilder::new("main", "get", u.clone());
        let c = f.param("c", u.clone(), ParamMode::RefMut);
        b.add_fn(f.finish(vec![ret(copy(c))]))
    };
    let worker = {
        let mut f = FnBuilder::new("main", "worker", Ty::Unit);
        let s = f.param("s", st_.clone(), ParamMode::Value);
        let lock = || st(StmtKind::WithLock { dst: None, mutex: place(s, vec![Proj::Deref]), callee: add, args: vec![Arg::Value(cint(1, U64))] });
        b.add_fn(f.finish(vec![lock(), lock(), lock(), drop_(s), ret_unit()]))
    };
    let mut f = FnBuilder::new("main", "main", Ty::Unit);
    let tt = Ty::Task(Box::new(Ty::Unit));
    let m = f.local("m", mt.clone());
    let so = f.temp(Ty::Option(Box::new(st_.clone())));
    let (sh, c1, c2) = (f.local("sh", st_.clone()), f.local("c1", st_.clone()), f.local("c2", st_.clone()));
    let (o1, o2) = (f.temp(Ty::Option(Box::new(tt.clone()))), f.temp(Ty::Option(Box::new(tt.clone()))));
    let (t1, t2) = (f.local("t1", tt.clone()), f.local("t2", tt.clone()));
    let v = f.temp(u.clone());
    let inner = vec![
        call(None, join, vec![Arg::Value(mov(t1))]),
        call(None, join, vec![Arg::Value(mov(t2))]),
        st(StmtKind::WithLock { dst: Some(v), mutex: place(sh, vec![Proj::Deref]), callee: get, args: vec![] }),
        call(None, intrinsic_id(Intrinsic::PrintUint), vec![Arg::Value(copy(v))]),
        drop_(sh),
        ret_unit(),
    ];
    let main = b.add_fn(f.finish(vec![
        call(Some(m), mutex_new, vec![Arg::Value(cint(0, U64))]),
        call(Some(so), shared_new, vec![Arg::Value(mov(m))]),
        switch(
            mov(so),
            vec![
                (
                    Pattern::Some(Some(sh)),
                    vec![
                        call(Some(c1), shared_clone, vec![Arg::Shared(pl(sh))]),
                        call(Some(c2), shared_clone, vec![Arg::Shared(pl(sh))]),
                        st(StmtKind::Spawn { dst: o1, callee: worker, args: vec![mov(c1)] }),
                        st(StmtKind::Spawn { dst: o2, callee: worker, args: vec![mov(c2)] }),
                        switch(
                            mov(o1),
                            vec![
                                (
                                    Pattern::Some(Some(t1)),
                                    vec![switch(mov(o2), vec![(Pattern::Some(Some(t2)), inner), (Pattern::None, vec![unreachable()])])],
                                ),
                                (Pattern::None, vec![unreachable()]),
                            ],
                        ),
                    ],
                ),
                (Pattern::None, vec![unreachable()]),
            ],
        ),
    ]));
    b.set_entry(main);
    let p = b.finish();
    for seed in 0..16 {
        let r = entry_run(&p, RunOptions { sched_seed: seed, ..RunOptions::default() });
        assert_eq!(r.outcome, Outcome::Returned(Value::Unit), "seed {seed}");
        assert_eq!(output(&r), "6", "seed {seed}");
        assert!(r.conformance.is_empty(), "seed {seed}: {:?}", r.conformance);
    }
}

#[test]
fn atomics_are_single_steps_with_wrapping_add() {
    let mut b = ProgramBuilder::new("atomics");
    let t = int(U8);
    let at = Ty::Atomic(Box::new(t.clone()));
    let new = sync(&mut b, SyncOp::AtomicNew, &[t.clone()]);
    let store = sync(&mut b, SyncOp::AtomicStore, &[t.clone()]);
    let swap = sync(&mut b, SyncOp::AtomicSwap, &[t.clone()]);
    let cas = sync(&mut b, SyncOp::AtomicCompareExchange, &[t.clone()]);
    let add = sync(&mut b, SyncOp::AtomicFetchAddWrap, &[t.clone()]);
    let load = sync(&mut b, SyncOp::AtomicLoad, &[t.clone()]);
    let into = sync(&mut b, SyncOp::AtomicIntoInner, &[t.clone()]);
    let mut f = FnBuilder::new("main", "main", Ty::Unit);
    let a = f.local("a", at.clone());
    let xs: Vec<LocalId> = (0..6).map(|_| f.temp(t.clone())).collect();
    let mut body = vec![
        call(Some(a), new, vec![Arg::Value(cint(1, U8))]),
        call(None, store, vec![Arg::Shared(pl(a)), Arg::Value(cint(250, U8))]),
        call(Some(xs[0]), swap, vec![Arg::Shared(pl(a)), Arg::Value(cint(251, U8))]),
        call(Some(xs[1]), cas, vec![Arg::Shared(pl(a)), Arg::Value(cint(9, U8)), Arg::Value(cint(0, U8))]),
        call(Some(xs[2]), cas, vec![Arg::Shared(pl(a)), Arg::Value(cint(251, U8)), Arg::Value(cint(254, U8))]),
        call(Some(xs[3]), add, vec![Arg::Shared(pl(a)), Arg::Value(cint(3, U8))]),
        call(Some(xs[4]), load, vec![Arg::Shared(pl(a))]),
        call(Some(xs[5]), into, vec![Arg::Value(mov(a))]),
    ];
    for x in &xs {
        body.extend(print_u64(&mut f, copy(*x)));
        body.push(print_str(intrinsic_id(Intrinsic::PrintStr), b" "));
    }
    body.push(ret_unit());
    let main = b.add_fn(f.finish(body));
    b.set_entry(main);
    let p = b.finish();
    let r = entry_run(&p, RunOptions::default());
    assert_eq!(r.outcome, Outcome::Returned(Value::Unit));
    assert_eq!(output(&r), "250 251 251 254 1 1 ");
}

#[test]
fn parking_permits_timeouts_and_deadlock() {
    let mut b = ProgramBuilder::new("park");
    let park = sync(&mut b, SyncOp::TaskPark, &[]);
    let unpark = sync(&mut b, SyncOp::TaskUnpark, &[]);
    let current = sync(&mut b, SyncOp::TaskCurrent, &[]);
    let pi = intrinsic_id(Intrinsic::PrintInt);
    let main = {
        let mut f = FnBuilder::new("main", "main", Ty::Unit);
        let me = f.temp(int(U64));
        let (r1, r2) = (f.temp(int(IntTy::I64)), f.temp(int(IntTy::I64)));
        b.add_fn(f.finish(vec![
            call(Some(me), current, vec![]),
            call(None, unpark, vec![Arg::Value(copy(me))]),
            call(Some(r1), park, vec![Arg::Value(cint(u64::MAX as i128, U64))]),
            call(None, pi, vec![Arg::Value(copy(r1))]),
            call(Some(r2), park, vec![Arg::Value(cint(5, U64))]),
            call(None, pi, vec![Arg::Value(copy(r2))]),
            ret_unit(),
        ]))
    };
    let stuck = {
        let mut f = FnBuilder::new("main", "stuck", Ty::Unit);
        let r = f.temp(int(IntTy::I64));
        b.add_fn(f.finish(vec![call(Some(r), park, vec![Arg::Value(cint(u64::MAX as i128, U64))]), ret_unit()]))
    };
    b.set_entry(main);
    let p = b.finish();
    let r = entry_run(&p, RunOptions::default());
    assert_eq!(r.outcome, Outcome::Returned(Value::Unit));
    let expected = if cfg!(any(target_os = "linux", windows)) { "0-110" } else { "0-60" };
    assert_eq!(output(&r), expected);
    let r = Interpreter::unvalidated(&p).run_function(stuck, &[], &[], &mut std::io::sink()).unwrap();
    assert!(matches!(&r.outcome, Outcome::Inconclusive(m) if m.starts_with("deadlock")), "{:?}", r.outcome);
}

#[test]
fn cancellation_of_a_parked_task_reports_the_native_error() {
    let mut b = ProgramBuilder::new("cancel");
    let result = int(IntTy::I64);
    let park = sync(&mut b, SyncOp::TaskPark, &[]);
    let cancel = sync(&mut b, SyncOp::TaskCancel, &[result.clone()]);
    let join = sync(&mut b, SyncOp::TaskJoin, &[result.clone()]);
    let mut worker = FnBuilder::new("main", "worker", result.clone());
    let status = worker.temp(result.clone());
    let worker = b.add_fn(worker.finish(vec![
        call(Some(status), park, vec![Arg::Value(cint(u64::MAX as i128, U64))]),
        ret(copy(status)),
    ]));
    let mut f = FnBuilder::new("main", "main", Ty::Unit);
    let task = Ty::Task(Box::new(result.clone()));
    let spawned = f.temp(Ty::Option(Box::new(task.clone())));
    let handle = f.local("handle", task);
    let status = f.temp(result);
    let stop = vec![
        call(None, cancel, vec![Arg::Shared(pl(handle))]),
        call(Some(status), join, vec![Arg::Value(mov(handle))]),
        call(None, intrinsic_id(Intrinsic::PrintInt), vec![Arg::Value(copy(status))]),
        ret_unit(),
    ];
    let main = b.add_fn(f.finish(vec![
        st(StmtKind::Spawn { dst: spawned, callee: worker, args: vec![] }),
        switch(mov(spawned), vec![(Pattern::Some(Some(handle)), stop), (Pattern::None, vec![unreachable()])]),
    ]));
    b.set_entry(main);
    let p = b.finish();
    let expected = if cfg!(any(target_os = "linux", windows)) { "-125" } else { "-89" };
    for sched_seed in 0..16 {
        let r = entry_run(&p, RunOptions { sched_seed, ..RunOptions::default() });
        assert_eq!(r.outcome, Outcome::Returned(Value::Unit));
        assert_eq!(output(&r), expected);
    }
}

#[test]
fn the_world_file_answers_time_rand_and_env() {
    let mut b = ProgramBuilder::new("world");
    let steady = host(&mut b, HostOp::SteadyMs);
    let nanos = host(&mut b, HostOp::SteadyNs);
    let env = host(&mut b, HostOp::EnvGet);
    let random = host(&mut b, HostOp::Random);
    let arg = host(&mut b, HostOp::Arg);
    let open = host(&mut b, HostOp::Open);
    let pi = intrinsic_id(Intrinsic::PrintInt);
    let mut f = FnBuilder::new("main", "main", Ty::Unit);
    let i64t = int(IntTy::I64);
    let rs: Vec<LocalId> = (0..9).map(|_| f.temp(i64t.clone())).collect();
    let name = f.local("name", Ty::Array(Box::new(int(U8)), 1));
    let out = f.local_mut("out", Ty::Array(Box::new(int(U8)), 4));
    let (k, kc, x) = (f.temp(int(USIZE)), f.temp(int(USIZE)), f.temp(int(U8)));
    let mut body = vec![
        call(Some(rs[0]), steady, vec![]),
        call(Some(rs[1]), steady, vec![]),
        let_(name, Rvalue::Array(vec![cint(b'K' as i128, U8)])),
        let_(out, Rvalue::Repeat { elem: cint(0, U8), len: 4 }),
        call(Some(rs[2]), env, vec![Arg::Shared(pl(name)), Arg::Mut(pl(out))]),
        call(Some(rs[3]), arg, vec![Arg::Value(cint(1, USIZE)), Arg::Mut(pl(out))]),
        call(Some(rs[4]), arg, vec![Arg::Value(cint(2, USIZE)), Arg::Mut(pl(out))]),
        call(Some(rs[5]), arg, vec![Arg::Value(cint(0, USIZE)), Arg::Mut(pl(out))]),
        call(Some(rs[6]), random, vec![Arg::Mut(pl(out)), Arg::Value(cint(1, USIZE))]),
        call(Some(rs[7]), nanos, vec![]),
        call(Some(rs[8]), nanos, vec![]),
    ];
    for r in &rs {
        body.push(call(None, pi, vec![Arg::Value(copy(*r))]));
        body.push(print_str(intrinsic_id(Intrinsic::PrintStr), b" "));
    }
    body.extend([let_(k, use_(cint(1, USIZE))), bounds_check(kc, copy(k), pl(out)), let_(x, Rvalue::Load(pl_index(pl(out), kc)))]);
    body.extend(print_u64(&mut f, copy(x)));
    let tail = f.temp(i64t.clone());
    body.push(call(Some(tail), steady, vec![]));
    body.push(ret_unit());
    let main = b.add_fn(f.finish(body));
    let fs = {
        let mut f = FnBuilder::new("main", "fs", Ty::Unit);
        let path = f.local("p", Ty::Array(Box::new(int(U8)), 1));
        let h = f.temp(i64t.clone());
        b.add_fn(f.finish(vec![
            let_(path, Rvalue::Array(vec![cint(b'/' as i128, U8)])),
            call(Some(h), open, vec![Arg::Shared(pl(path)), Arg::Value(cint(1, USIZE)), Arg::Value(cint(0, U8))]),
            ret_unit(),
        ]))
    };
    b.set_entry(main);
    let p = b.finish();
    let world = World::from_json(r#"{"env":{"K":"value"},"args":["oversize","xy"],"steady_ms":[10,20,30,9223372036854775807],"random_hex":"ab"}"#).unwrap();
    let interp = Interpreter::unvalidated(&p).with_world(world);
    let enobufs = if cfg!(any(target_os = "linux", windows)) { 105 } else { 55 };
    // Each run consumes its own clock and random sequences from the beginning.
    for _ in 0..2 {
        let r = interp.run_entry(&mut std::io::sink()).unwrap().run;
        assert!(matches!(&r.outcome, Outcome::Inconclusive(m) if m.contains("steady_ms")), "{:?}", r.outcome);
        // Arg 1 writes "xy". Missing and oversized arguments leave it intact. Random overwrites byte 0.
        assert_eq!(output(&r), format!("10 20 5 2 -2 -{enobufs} 0 30000000 -34 121"));
    }
    let err = Interpreter::unvalidated(&p).run_function(fs, &[], &[], &mut std::io::sink()).unwrap_err();
    assert!(err.to_string().contains("os_open requires checked native execution"), "{err}");
}

#[test]
fn range_checks_and_window_loans() {
    let mut b = ProgramBuilder::new("ranges");
    let reverse = heap(&mut b, HeapOp::VecReverse, int(U8));
    let window = |b: &mut ProgramBuilder, hi: i128, name: &str| {
        let mut f = FnBuilder::new("main", name, int(U8));
        let a = f.local_mut("a", Ty::Array(Box::new(int(U8)), 4));
        let (lo_d, hi_d) = (f.temp(int(USIZE)), f.temp(int(USIZE)));
        let (k, kc, x) = (f.temp(int(USIZE)), f.temp(int(USIZE)), f.temp(int(U8)));
        b.add_fn(f.finish(vec![
            let_(a, Rvalue::Array((1..=4).map(|v| cint(v, U8)).collect())),
            st(StmtKind::RangeCheck { place: pl(a), lo: cint(1, USIZE), hi: cint(hi, USIZE), lo_dst: lo_d, hi_dst: hi_d }),
            call(None, reverse, vec![Arg::Mut(place(a, vec![Proj::Range(lo_d, hi_d)]))]),
            let_(k, use_(cint(1, USIZE))),
            bounds_check(kc, copy(k), pl(a)),
            let_(x, Rvalue::Load(pl_index(pl(a), kc))),
            ret(copy(x)),
        ]))
    };
    let ok = window(&mut b, 3, "ok");
    let bad = window(&mut b, 5, "bad");
    let p = b.finish();
    let i = Interpreter::unvalidated(&p);
    assert_eq!(i.run_function(ok, &[], &[], &mut std::io::sink()).unwrap().outcome, Outcome::Returned(Value::int(3, U8)));
    let r = i.run_function(bad, &[], &[], &mut std::io::sink()).unwrap();
    assert!(matches!(&r.outcome, Outcome::Fault(f) if f.class == FaultClass::Bounds), "{:?}", r.outcome);
}

#[test]
fn constant_loans_and_linearity_conformance() {
    let mut b = ProgramBuilder::new("linear");
    let k = b.add_const("main", "K", int(U32), s_mint(5, U32));
    let read = {
        let mut f = FnBuilder::new("main", "read", int(U32));
        let x = f.param("x", int(U32), ParamMode::Ref);
        b.add_fn(f.finish(vec![ret(copy(x))]))
    };
    let lend = {
        let mut f = FnBuilder::new("main", "lend", int(U32));
        let r = f.temp(int(U32));
        b.add_fn(f.finish(vec![call(Some(r), read, vec![Arg::Const(k as u32)]), ret(copy(r))]))
    };
    let handle = b.add_struct("main", "Handle", &[("fd", int(U32))], false);
    let mk = |b: &mut ProgramBuilder, name: &str, dropped: bool| {
        let mut f = FnBuilder::new("main", name, Ty::Unit);
        let h = f.local("h", Ty::Struct(handle));
        let mut body = vec![let_(h, Rvalue::Struct { ty: handle, fields: vec![cint(3, U32)] })];
        if dropped {
            body.push(drop_(h));
        }
        body.push(ret_unit());
        b.add_fn(f.finish(body))
    };
    let leaks = mk(&mut b, "leaks", false);
    let drops = mk(&mut b, "drops", true);
    let mut p = b.finish();
    if let TypeDef::Struct(s) = &mut p.types[handle.index()] {
        s.linear = true;
    }
    let i = Interpreter::unvalidated(&p);
    let run = |f: FnId| i.run_function(f, &[], &[], &mut std::io::sink()).unwrap();
    assert_eq!(run(lend).outcome, Outcome::Returned(Value::int(5, U32)));
    let r = run(leaks);
    assert_eq!(r.outcome, Outcome::Returned(Value::Unit));
    assert!(matches!(r.conformance.as_slice(), [v] if v.reason.contains("not consumed")), "{:?}", r.conformance);
    let r = run(drops);
    assert!(matches!(r.conformance.as_slice(), [v] if v.reason.contains("linear value")), "{:?}", r.conformance);
}

#[test]
fn specification_maps_sets_tags_and_capacity() {
    use crate::spec_eval::{Env, Evaluator};
    use crate::value::Slot;
    let p = ProgramBuilder::new("specs").finish();
    let n = |v: i128| Box::new(s_int(v));
    let node = |kind: SpecKind| Box::new(Spec::new(kind, Ty::MathInt, Span::DUMMY));
    let set = node(SpecKind::SetInsert(node(SpecKind::SetInsert(node(SpecKind::SetEmpty), n(1))), n(1)));
    let map = node(SpecKind::MapInsert(node(SpecKind::MapEmpty), n(1), n(2)));
    let vt = Ty::Vec(Box::new(int(U8)));
    let slots = vec![
        Slot::Val(Value::Vec(vec![Value::int(1, U8)], 5)),
        Slot::Val(Value::Option(Some(Box::new(Value::int(1, U8))))),
    ];
    let env = Env::new(&slots, None);
    let mut ev = Evaluator::new(&p, Limits::default());
    let eval = |ev: &mut Evaluator, k: SpecKind| ev.eval(&env, &Spec::new(k, Ty::MathInt, Span::DUMMY)).ok();
    assert_eq!(eval(&mut ev, SpecKind::SetLen(set.clone())), Some(SpecValue::int(1)));
    assert_eq!(eval(&mut ev, SpecKind::SetContains(set.clone(), n(2))), Some(SpecValue::Bool(false)));
    assert_eq!(eval(&mut ev, SpecKind::SetLen(node(SpecKind::SetRemove(set, n(1))))), Some(SpecValue::int(0)));
    assert_eq!(
        eval(&mut ev, SpecKind::MapGet(map.clone(), n(1))),
        Some(SpecValue::Option(Some(std::sync::Arc::new(SpecValue::int(2)))))
    );
    assert_eq!(eval(&mut ev, SpecKind::MapGet(node(SpecKind::MapRemove(map.clone(), n(1))), n(1))), Some(SpecValue::Option(None)));
    assert_eq!(eval(&mut ev, SpecKind::SetLen(node(SpecKind::MapDom(map)))), Some(SpecValue::int(1)));
    assert_eq!(eval(&mut ev, SpecKind::Capacity(Box::new(s_local(LocalId(0), vt.clone())))), Some(SpecValue::int(5)));
    let opt = Ty::Option(Box::new(int(U8)));
    assert_eq!(eval(&mut ev, SpecKind::Tag(Box::new(s_local(LocalId(1), opt)))), Some(SpecValue::int(1)));
    assert_eq!(eval(&mut ev, SpecKind::IntMax(IntTy::U128)), Some(SpecValue::Int(IntTy::U128.max_big())));
    // `wf` of a Vec, a u128 and a map.
    assert_eq!(ev.wf(&SpecValue::seq(vec![SpecValue::int(255)]), &vt).ok(), Some(true));
    assert_eq!(ev.wf(&SpecValue::seq(vec![SpecValue::int(256)]), &vt).ok(), Some(false));
    assert_eq!(ev.wf(&SpecValue::Int(IntTy::U128.max_big()), &int(IntTy::U128)).ok(), Some(true));
}

#[test]
fn entry_growth_uses_the_byte_budget_before_consulting_the_oracle() {
    let mut b = ProgramBuilder::new("entries");
    let bytes = Ty::Vec(Box::new(int(U8)));
    let entry = Ty::Struct(b.add_struct("main", "Entry", &[("key", bytes.clone()), ("value", bytes)], false));
    let new = heap(&mut b, HeapOp::VecNew, entry.clone());
    let reserve = heap(&mut b, HeapOp::VecTryReserve, entry.clone());
    let capacity = heap(&mut b, HeapOp::VecCapacity, entry.clone());
    let mut f = FnBuilder::new("main", "main", Ty::Unit);
    let v = f.local_mut("v", Ty::Vec(Box::new(entry)));
    let mut body = vec![call(Some(v), new, vec![])];
    // The interpreter keeps only the logical capacity. No large block is allocated.
    let limit = (1_i128 << 62) / 48;
    let half = limit / 2;
    for n in [limit + 1, half + 1, half + 2, limit, limit, limit + 1] {
        let ok = f.temp(Ty::Bool);
        let cap = f.temp(int(USIZE));
        body.push(call(Some(ok), reserve, vec![Arg::Mut(pl(v)), Arg::Value(cint(n, USIZE))]));
        body.push(call(None, intrinsic_id(Intrinsic::PrintBool), vec![Arg::Value(copy(ok))]));
        body.push(call(Some(cap), capacity, vec![Arg::Shared(pl(v))]));
        body.extend(print_u64(&mut f, copy(cap)));
    }
    body.extend([drop_(v), ret_unit()]);
    let main = b.add_fn(f.finish(body));
    b.set_entry(main);
    let p = b.finish();
    let run = entry_run(&p, RunOptions::default());
    assert_eq!(output(&run), format!("false0true{}true{}true{limit}true{limit}false{limit}", half + 1, half + 2));
    assert_eq!(run.allocations, 3);
    let run = entry_run(&p, RunOptions { alloc_failure: AllocFailure::At(0), ..RunOptions::default() });
    assert_eq!(output(&run), format!("false0false0true{}true{limit}true{limit}false{limit}", half + 2));
    assert_eq!(run.allocations, 3);
}
