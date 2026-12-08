//! Execution semantics (ch. 03 §4): faults and their identities, propagation, moves,
//! reference write-back, loop heads, recursion, resource limits, erasure, determinism.

use makoto_core::*;
use makoto_interp::*;
use makoto_validate::build::*;
use makoto_validate::samples;

const U8: IntTy = IntTy::U8;
const U32: IntTy = IntTy::U32;
const U64: IntTy = IntTy::U64;
const I32: IntTy = IntTy::I32;
const USIZE: IntTy = IntTy::Usize;

fn int(v: i128, t: IntTy) -> Value {
    Value::Int(v, t)
}

fn run(p: &Program, name: &str, args: &[Value]) -> Run {
    let f = find_fn(p, "main", name).unwrap_or_else(|| panic!("no fn {name}"));
    Interpreter::new(p).unwrap().run_function(f, args, &[], &mut Vec::new()).unwrap()
}

fn fault_id(r: &Run) -> String {
    match &r.outcome {
        Outcome::Fault(f) => f.id(),
        other => panic!("expected a fault, got {other:?}"),
    }
}

#[test]
fn every_fault_class_with_its_identity() {
    let p = samples::faults();
    assert_eq!(fault_id(&run(&p, "add_i32", &[int(i32::MAX as i128, I32), int(1, I32)])), "main::add_i32#s0.overflow.1");
    assert_eq!(fault_id(&run(&p, "sub_i32", &[int(i32::MIN as i128, I32), int(1, I32)])), "main::sub_i32#s0.overflow.1");
    assert_eq!(fault_id(&run(&p, "mul_u8", &[int(16, U8), int(16, U8)])), "main::mul_u8#s0.overflow.1");
    assert_eq!(fault_id(&run(&p, "neg_i32", &[int(i32::MIN as i128, I32)])), "main::neg_i32#s0.overflow.1");
    assert_eq!(fault_id(&run(&p, "div_i32", &[int(1, I32), int(0, I32)])), "main::div_i32#s0.div_zero.1");
    assert_eq!(fault_id(&run(&p, "div_i32", &[int(i32::MIN as i128, I32), int(-1, I32)])), "main::div_i32#s0.div_zero.1");
    assert_eq!(fault_id(&run(&p, "rem_i32", &[int(i32::MIN as i128, I32), int(-1, I32)])), "main::rem_i32#s0.div_zero.1");
    assert_eq!(fault_id(&run(&p, "shl_u32", &[int(1, U32), int(32, U32)])), "main::shl_u32#s0.shift.1");
    assert_eq!(fault_id(&run(&p, "shl_u32", &[int(3, U32), int(31, U32)])), "main::shl_u32#s0.overflow.1");
    assert_eq!(fault_id(&run(&p, "shl_wrap_u32", &[int(3, U32), int(32, U32)])), "main::shl_wrap_u32#s0.shift.1");
    assert_eq!(fault_id(&run(&p, "shr_i64", &[int(-1, IntTy::I64), int(64, U32)])), "main::shr_i64#s0.shift.1");
    assert_eq!(fault_id(&run(&p, "cast_i32_u8", &[int(256, I32)])), "main::cast_i32_u8#s0.overflow.1");
    assert_eq!(fault_id(&run(&p, "cast_i32_u8", &[int(-1, I32)])), "main::cast_i32_u8#s0.overflow.1");
    let arr = Value::Array(vec![int(1, U32), int(2, U32)]);
    assert_eq!(fault_id(&run(&p, "load_u32", &[arr.clone(), int(2, USIZE)])), "main::load_u32#s0.bounds.1");
    assert_eq!(fault_id(&run(&p, "store_u32", &[arr.clone(), int(9, USIZE), int(1, U32)])), "main::store_u32#s0.bounds.1");
    assert_eq!(fault_id(&run(&p, "load_u32", &[Value::Array(vec![]), int(0, USIZE)])), "main::load_u32#s0.bounds.1");
    assert_eq!(fault_id(&run(&p, "never", &[])), "main::never#s0.unreachable.1");
    // In range: no fault.
    assert_eq!(run(&p, "load_u32", &[arr, int(1, USIZE)]).outcome, Outcome::Returned(int(2, U32)));
}

#[test]
fn a_fault_keeps_its_originating_identity_through_callers_and_stops_output() {
    // main prints, calls outer, which calls add_i32 out of range; then would print again.
    let mut p = samples::faults();
    let add = find_fn(&p, "main", "add_i32").unwrap();
    let mut pb_fns = std::mem::take(&mut p.fns);
    let outer = {
        let mut f = FnBuilder::new("main", "outer", Ty::Int(I32));
        let t = f.temp(Ty::Int(I32));
        f.finish(vec![call(Some(t), add, vec![Arg::Value(cint(i32::MAX as i128, I32)), Arg::Value(cint(1, I32))]), ret(copy(t))])
    };
    pb_fns.push(outer);
    let outer_id = FnId(pb_fns.len() as u32 - 1);
    let main_id = p.entry.unwrap();
    let println = intrinsic_id(Intrinsic::Println);
    {
        let main = &mut pb_fns[main_id.index()];
        let t = LocalId(main.locals.len() as u32);
        main.locals.push(LocalDecl { origin: LocalOrigin::Temp(999), ty: Ty::Int(I32), ghost: false, mutable: false, span: makoto_base::Span::DUMMY });
        let body = main.body.as_mut().unwrap();
        body.insert(0, call(None, println, vec![]));
        body.insert(1, call(Some(t), outer_id, vec![]));
        number_sites(body);
    }
    p.fns = pb_fns;
    let mut sink = Vec::new();
    let r = Interpreter::new(&p).unwrap().run_entry(&mut sink).unwrap();
    assert_eq!(sink, b"\n", "output before the fault is kept, nothing after");
    assert_eq!(r.exit_status, None);
    match &r.run.outcome {
        Outcome::Fault(f) => {
            assert_eq!(f.id(), "main::add_i32#s0.overflow.1");
            assert_eq!(f.item, QName::new("main", "add_i32"));
            assert_eq!(f.class, FaultClass::Overflow);
        }
        other => panic!("{other:?}"),
    }
}

/// `fn f(a: [u8; 3]) -> u8 { let mut b = a; b[0] = 9; let x = a[0]; return x; }` — copies
/// do not alias.
#[test]
fn value_semantics_and_moves() {
    let mut pb = ProgramBuilder::new("t");
    let arr = Ty::Array(Box::new(Ty::Int(U8)), 3);
    let mut f = FnBuilder::new("main", "f", Ty::Int(U8));
    let a = f.param("a", arr.clone(), ParamMode::Value);
    let b = f.local_mut("b", arr.clone());
    let i0 = f.temp(Ty::Int(USIZE));
    let i1 = f.temp(Ty::Int(USIZE));
    let x = f.temp(Ty::Int(U8));
    pb.add_fn(f.finish(vec![
        let_(b, use_(copy(a))),
        bounds_check(i0, cint(0, USIZE), pl(b)),
        assign(pl_index(pl(b), i0), cint(9, U8)),
        bounds_check(i1, cint(0, USIZE), pl(a)),
        let_(x, Rvalue::Load(pl_index(pl(a), i1))),
        ret(copy(x)),
    ]));
    // A non-Copy struct moved into a callee that returns a field.
    let s = pb.add_struct("main", "S", &[("v", Ty::Int(U8))], false);
    let take = {
        let mut f = FnBuilder::new("main", "take", Ty::Int(U8));
        let x = f.param("x", Ty::Struct(s), ParamMode::Value);
        let t = f.temp(Ty::Int(U8));
        pb.add_fn(f.finish(vec![let_(t, Rvalue::Load(pl_field(x, &[0]))), ret(copy(t))]))
    };
    let mut g = FnBuilder::new("main", "g", Ty::Int(U8));
    let v = g.local_mut("v", Ty::Struct(s));
    let r1 = g.temp(Ty::Int(U8));
    let r2 = g.temp(Ty::Int(U8));
    let sum = g.temp(Ty::Int(U8));
    let fresh = g.temp(Ty::Struct(s));
    pb.add_fn(g.finish(vec![
        let_(v, Rvalue::Struct { ty: s, fields: vec![cint(4, U8)] }),
        call(Some(r1), take, vec![Arg::Value(mov(v))]),
        // Re-initialized as a whole after the move.
        let_(fresh, Rvalue::Struct { ty: s, fields: vec![cint(5, U8)] }),
        assign(pl(v), mov(fresh)),
        call(Some(r2), take, vec![Arg::Value(mov(v))]),
        let_(sum, bin(BinOp::Add, copy(r1), copy(r2))),
        ret(copy(sum)),
    ]));
    let main = pb.add_fn(FnBuilder::new("main", "main", Ty::Unit).finish(vec![ret_unit()]));
    pb.set_entry(main);
    let p = pb.finish();
    assert_eq!(run(&p, "f", &[Value::Array(vec![int(1, U8), int(2, U8), int(3, U8)])]).outcome, Outcome::Returned(int(1, U8)));
    assert_eq!(run(&p, "g", &[]).outcome, Outcome::Returned(int(9, U8)));
}

#[test]
fn lengths_of_field_and_slice_loans_preserve_index_faults() {
    let mut pb = ProgramBuilder::new("t");
    let bytes = Ty::Int(U8);
    let packet = pb.add_struct("main", "Packet", &[("bytes", Ty::Array(Box::new(bytes.clone()), 3))], false);
    let mut f = FnBuilder::new("main", "length", Ty::Int(USIZE));
    let slice = f.param("slice", Ty::Slice(Box::new(bytes.clone())), ParamMode::Ref);
    let length = f.temp(Ty::Int(USIZE));
    let measure = pb.add_fn(f.finish(vec![let_(length, Rvalue::Len(pl(slice))), ret(copy(length))]));
    let mut g = FnBuilder::new("main", "read_field", bytes.clone());
    let packet_arg = g.param("packet", Ty::Struct(packet), ParamMode::Ref);
    let offset = g.param("offset", Ty::Int(USIZE), ParamMode::Value);
    let index = g.temp(Ty::Int(USIZE));
    let value = g.temp(bytes);
    let field = pl_field(packet_arg, &[0]);
    pb.add_fn(g.finish(vec![
        bounds_check(index, copy(offset), field.clone()),
        let_(value, Rvalue::Load(pl_index(field, index))), ret(copy(value)),
    ]));
    let mut h = FnBuilder::new("main", "field_length", Ty::Int(USIZE));
    let packet_arg = h.param("packet", Ty::Struct(packet), ParamMode::Ref);
    let n = h.temp(Ty::Int(USIZE));
    pb.add_fn(h.finish(vec![call(Some(n), measure, vec![Arg::Shared(pl_field(packet_arg, &[0]))]), ret(copy(n))]));
    let main = pb.add_fn(FnBuilder::new("main", "main", Ty::Unit).finish(vec![ret_unit()]));
    pb.set_entry(main);
    let p = pb.finish();
    let arg = Value::Struct(packet, vec![Value::Array(vec![int(4, U8), int(6, U8), int(8, U8)])]);
    assert_eq!(run(&p, "length", &[Value::Array(vec![])]).outcome, Outcome::Returned(int(0, USIZE)));
    assert_eq!(run(&p, "field_length", std::slice::from_ref(&arg)).outcome, Outcome::Returned(int(3, USIZE)));
    assert_eq!(run(&p, "read_field", &[arg.clone(), int(2, USIZE)]).outcome, Outcome::Returned(int(8, U8)));
    assert_eq!(fault_id(&run(&p, "read_field", &[arg, int(3, USIZE)])), "main::read_field#s0.bounds.1");
}

#[test]
fn read_only_reborrow_preserves_snapshots_and_mutable_results() {
    let mut pb = ProgramBuilder::new("t");
    let slice = Ty::Slice(Box::new(Ty::Int(U8)));
    let first = |id| s_index(s_view(s_local(id, slice.clone())), s_int(0));
    let mut peek = FnBuilder::new("main", "peek", Ty::Int(U8));
    let data = peek.param("data", slice.clone(), ParamMode::Ref);
    peek.ensures(s_eq(s_result(Ty::Int(U8)), first(data)));
    let i = peek.temp(Ty::Int(USIZE));
    let value = peek.temp(Ty::Int(U8));
    let peek = pb.add_fn(peek.finish(vec![
        bounds_check(i, cint(0, USIZE), pl(data)),
        let_(value, Rvalue::Load(pl_index(pl(data), i))), ret(copy(value)),
    ]));

    let mut replace = FnBuilder::new("main", "replace", Ty::Int(U8));
    let data = replace.param("data", slice.clone(), ParamMode::RefMut);
    replace.ensures(s_eq(s_result(Ty::Int(U8)), s_old(first(data))));
    replace.ensures(s_eq(first(data), s_mint(9, U8)));
    let before = replace.temp(Ty::Int(U8));
    let j = replace.temp(Ty::Int(USIZE));
    let replace = pb.add_fn(replace.finish(vec![
        call(Some(before), peek, vec![Arg::Shared(pl(data))]),
        bounds_check(j, cint(0, USIZE), pl(data)),
        assign(pl_index(pl(data), j), cint(9, U8)), ret(copy(before)),
    ]));
    let mut forward = FnBuilder::new("main", "forward", Ty::Int(U8));
    let data = forward.param("data", slice, ParamMode::RefMut);
    let result = forward.temp(Ty::Int(U8));
    pb.add_fn(forward.finish(vec![call(Some(result), replace, vec![Arg::Mut(pl(data))]), ret(copy(result))]));
    let p = pb.finish();
    let r = run(&p, "forward", &[Value::Array(vec![int(3, U8)])]);
    assert_eq!(r.outcome, Outcome::Returned(int(3, U8)));
    assert_eq!(r.referents, vec![Some(Value::Array(vec![int(9, U8)]))]);
    assert_eq!((r.stats.held, r.stats.failed, r.stats.unknown, r.stats.ill_defined), (3, 0, 0, 0));
    assert_eq!(fault_id(&run(&p, "forward", &[Value::Array(vec![])])), "main::peek#s0.bounds.1");
}

#[test]
fn a_ghost_argument_observes_a_mutable_slices_entry_value() {
    let mut pb = ProgramBuilder::new("t");
    let mut check = FnBuilder::new("main", "check", Ty::Unit);
    let original = check.param("original", Ty::Int(U8), ParamMode::Ghost);
    check.requires(s_eq(check.var(original), s_mint(3, U8)));
    let check = pb.add_fn(check.finish(vec![ret_unit()]));

    let mut f = FnBuilder::new("main", "overwrite", Ty::Unit);
    let data = f.param("data", Ty::Slice(Box::new(Ty::Int(U8))), ParamMode::RefMut);
    let index = f.temp(Ty::Int(USIZE));
    let old_first = s_old(s_index(s_view(f.var(data)), s_int(0)));
    let overwrite = pb.add_fn(f.finish(vec![
        bounds_check(index, cint(0, USIZE), pl(data)),
        assign(pl_index(pl(data), index), cint(7, U8)),
        if_(cbool(true), vec![call_ghost(None, check, vec![], vec![old_first])], vec![]),
        ret_unit(),
    ]));
    let p = pb.finish();
    for checking in [true, false] {
        let runner = Interpreter::new(&p).unwrap().with_contract_checking(checking);
        let r = runner.run_function(overwrite, &[Value::Array(vec![int(3, U8)])], &[], &mut Vec::new()).unwrap();
        assert_eq!(r.outcome, Outcome::Returned(Value::Unit));
        assert_eq!(r.referents, vec![Some(Value::Array(vec![int(7, U8)]))]);
        assert_eq!((r.stats.held, r.stats.failed, r.stats.unknown, r.stats.ill_defined), (checking.into(), 0, 0, 0));
    }
}

#[test]
fn recursive_reborrow_measures_the_value_before_the_write() {
    let mut pb = ProgramBuilder::new("t");
    let id = pb.reserve_fn();
    let mut f = FnBuilder::new("main", "drain", Ty::Unit);
    let data = f.param("data", Ty::Slice(Box::new(Ty::Int(U8))), ParamMode::RefMut);
    f.decreases(s_lift(s_index(s_view(f.var(data)), s_int(0))));
    let i = f.temp(Ty::Int(USIZE));
    let value = f.temp(Ty::Int(U8));
    let done = f.temp(Ty::Bool);
    let next = f.temp(Ty::Int(U8));
    pb.define_fn(id, f.finish(vec![
        bounds_check(i, cint(0, USIZE), pl(data)),
        let_(value, Rvalue::Load(pl_index(pl(data), i))),
        let_(done, bin(BinOp::Eq, copy(value), cint(0, U8))),
        if_(copy(done), vec![ret_unit()], vec![]),
        let_(next, bin(BinOp::Sub, copy(value), cint(1, U8))),
        assign(pl_index(pl(data), i), copy(next)),
        call(None, id, vec![Arg::Mut(pl(data))]), ret_unit(),
    ]));
    let p = pb.finish();
    let r = run(&p, "drain", &[Value::Array(vec![int(3, U8)])]);
    assert_eq!(r.outcome, Outcome::Returned(Value::Unit));
    assert_eq!(r.referents, vec![Some(Value::Array(vec![int(0, U8)]))]);
    assert_eq!((r.stats.held, r.stats.failed, r.stats.unknown, r.stats.ill_defined), (3, 0, 0, 0));
}

/// Write-back through two levels of `&mut` forwarding and a field loan.
#[test]
fn reference_write_back() {
    let mut pb = ProgramBuilder::new("t");
    let pair = pb.add_struct("main", "Pair", &[("a", Ty::Array(Box::new(Ty::Int(U32)), 2)), ("n", Ty::Int(U32))], false);
    // fn set(x: &mut [u32], v: u32) { x[1] = v; }
    let set = {
        let mut f = FnBuilder::new("main", "set", Ty::Unit);
        let x = f.param("x", Ty::Slice(Box::new(Ty::Int(U32))), ParamMode::RefMut);
        let v = f.param("v", Ty::Int(U32), ParamMode::Value);
        let i = f.temp(Ty::Int(USIZE));
        pb.add_fn(f.finish(vec![bounds_check(i, cint(1, USIZE), pl(x)), assign(pl_index(pl(x), i), copy(v)), ret_unit()]))
    };
    // fn fwd(p: &mut Pair) { set(&mut p.a, 7); p.n = 5; }
    let fwd = {
        let mut f = FnBuilder::new("main", "fwd", Ty::Unit);
        let p = f.param("p", Ty::Struct(pair), ParamMode::RefMut);
        pb.add_fn(f.finish(vec![
            call(None, set, vec![Arg::Mut(pl_field(p, &[0])), Arg::Value(cint(7, U32))]),
            assign(pl_field(p, &[1]), cint(5, U32)),
            ret_unit(),
        ]))
    };
    let _ = fwd;
    let main = pb.add_fn(FnBuilder::new("main", "main", Ty::Unit).finish(vec![ret_unit()]));
    pb.set_entry(main);
    let p = pb.finish();
    let before = Value::Struct(TypeId(0), vec![Value::Array(vec![int(1, U32), int(2, U32)]), int(3, U32)]);
    let r = run(&p, "fwd", &[before]);
    assert_eq!(r.outcome, Outcome::Returned(Value::Unit));
    assert_eq!(
        r.referents,
        vec![Some(Value::Struct(TypeId(0), vec![Value::Array(vec![int(1, U32), int(7, U32)]), int(5, U32)]))]
    );
}

/// A loop whose head calls a function and can return:
/// `while { let c = step(i); if c == 0 { return 100; } let t = i < 10 } … do { i = i + 1 }`.
#[test]
fn loop_heads_run_before_every_test_and_may_return() {
    let mut pb = ProgramBuilder::new("t");
    let print_uint = intrinsic_id(Intrinsic::PrintUint);
    let step = {
        let mut f = FnBuilder::new("main", "step", Ty::Int(U64));
        f.uses(Effect::Io);
        let i = f.param("i", Ty::Int(U64), ParamMode::Value);
        let r = f.temp(Ty::Int(U64));
        pb.add_fn(f.finish(vec![
            call(None, print_uint, vec![Arg::Value(copy(i))]),
            let_(r, bin(BinOp::Sub, cint(5, U64), copy(i))),
            ret(copy(r)),
        ]))
    };
    let mut f = FnBuilder::new("main", "f", Ty::Int(U64));
    f.uses(Effect::Io);
    let stop = f.param("stop", Ty::Bool, ParamMode::Value);
    let i = f.local_mut("i", Ty::Int(U64));
    let c = f.temp(Ty::Int(U64));
    let z = f.temp(Ty::Bool);
    let both = f.temp(Ty::Bool);
    let t = f.temp(Ty::Bool);
    let n = f.temp(Ty::Int(U64));
    let measure = s_sub(s_int(10), s_lift(f.var(i)));
    let inv = s_le(s_lift(f.var(i)), s_int(10));
    pb.add_fn(f.finish(vec![
        let_(i, use_(cint(0, U64))),
        while_(
            vec![
                call(Some(c), step, vec![Arg::Value(copy(i))]),
                let_(z, bin(BinOp::Eq, copy(c), cint(3, U64))),
                // both = z && stop, lowered to control flow.
                if_(copy(z), vec![let_(both, use_(copy(stop)))], vec![let_(both, use_(cbool(false)))]),
                if_(copy(both), vec![ret(cint(100, U64))], vec![]),
                let_(t, bin(BinOp::Lt, copy(i), cint(4, U64))),
            ],
            copy(t),
            vec![inv],
            vec![measure],
            vec![let_(n, bin(BinOp::Add, copy(i), cint(1, U64))), assign(pl(i), copy(n))],
        ),
        ret(copy(i)),
    ]));
    let main = pb.add_fn(FnBuilder::new("main", "main", Ty::Unit).finish(vec![ret_unit()]));
    pb.set_entry(main);
    let p = pb.finish();
    // Without stopping: heads at i = 0..=4 print, the test fails at i = 4.
    let r = run(&p, "f", &[Value::Bool(false)]);
    assert_eq!(r.output, b"01234");
    assert_eq!(r.outcome, Outcome::Returned(int(4, U64)));
    assert!(r.contracts_ok(), "{:#?}", r.violations);
    // With stopping: the head returns when step(i) == 3, i.e. i == 2.
    let r = run(&p, "f", &[Value::Bool(true)]);
    assert_eq!(r.output, b"012");
    assert_eq!(r.outcome, Outcome::Returned(int(100, U64)));
}

/// `while { print_uint(7); return 3 } test false invariant true decreases 1 do {}`: the head
/// runs once, the invariant and measure are checked once, there is no condition read.
#[test]
fn loops_whose_head_returns() {
    let mut pb = ProgramBuilder::new("t");
    let print_uint = intrinsic_id(Intrinsic::PrintUint);
    let mut f = FnBuilder::new("main", "f", Ty::Int(U64));
    f.uses(Effect::Io);
    pb.add_fn(f.finish(vec![while_exiting_head(
        vec![call(None, print_uint, vec![Arg::Value(cint(7, U64))]), ret(cint(3, U64))],
        vec![s_bool(true)],
        vec![s_int(1)],
    )]));
    let main = pb.add_fn(FnBuilder::new("main", "main", Ty::Unit).finish(vec![ret_unit()]));
    pb.set_entry(main);
    let p = pb.finish();
    let r = run(&p, "f", &[]);
    assert_eq!(r.output, b"7");
    assert_eq!(r.outcome, Outcome::Returned(int(3, U64)));
    assert_eq!(r.stats, CheckStats { held: 1, ..CheckStats::default() }, "invariant_entry only");
}

#[test]
fn recursion_depth_and_step_limits_are_resource_limits() {
    let mut pb = ProgramBuilder::new("t");
    let down = pb.reserve_fn();
    let mut f = FnBuilder::new("main", "down", Ty::Int(U64));
    let n = f.param("n", Ty::Int(U64), ParamMode::Value);
    f.decreases(s_lift(f.var(n)));
    let z = f.temp(Ty::Bool);
    let m = f.temp(Ty::Int(U64));
    let r = f.temp(Ty::Int(U64));
    let s = f.temp(Ty::Int(U64));
    pb.define_fn(
        down,
        f.finish(vec![
            let_(z, bin(BinOp::Eq, copy(n), cint(0, U64))),
            if_(copy(z), vec![ret(cint(0, U64))], vec![]),
            let_(m, bin(BinOp::Sub, copy(n), cint(1, U64))),
            call(Some(r), down, vec![Arg::Value(copy(m))]),
            let_(s, bin(BinOp::Add, copy(r), cint(1, U64))),
            ret(copy(s)),
        ]),
    );
    // fn spin() { while true decreases 0 {} return; }
    pb.add_fn(
        FnBuilder::new("main", "spin", Ty::Unit)
            .finish(vec![while_(vec![], cbool(true), vec![], vec![s_int(0)], vec![]), ret_unit()]),
    );
    let main = pb.add_fn(FnBuilder::new("main", "main", Ty::Unit).finish(vec![ret_unit()]));
    pb.set_entry(main);
    let p = pb.finish();
    let interp = Interpreter::new(&p).unwrap();
    let r = interp.run_function(down, &[int(1500, U64)], &[], &mut Vec::new()).unwrap();
    assert_eq!(r.outcome, Outcome::Returned(int(1500, U64)));
    assert!(r.contracts_ok());
    let r = interp.run_function(down, &[int(5000, U64)], &[], &mut Vec::new()).unwrap();
    assert_eq!(r.outcome, Outcome::ResourceLimit(ResourceLimit::CallDepth(2000)));
    let small = Interpreter::new(&p).unwrap().with_limits(Limits { max_steps: 10_000, ..Limits::default() });
    let spin = find_fn(&p, "main", "spin").unwrap();
    let r = small.run_function(spin, &[], &[], &mut Vec::new()).unwrap();
    assert_eq!(r.outcome, Outcome::ResourceLimit(ResourceLimit::Steps(10_000)));
    // The constant measure never decreases: a termination violation at every back edge.
    assert!(r.violations.iter().all(|v| v.id.to_string() == "main::spin#s0.termination.1"));
    assert!(!r.violations.is_empty());
}

#[test]
fn contract_checking_does_not_change_execution() {
    for (name, p) in samples::all() {
        let a = Interpreter::new(&p).unwrap().run_entry(&mut Vec::new()).unwrap();
        let b = Interpreter::new(&p).unwrap().with_contract_checking(false).run_entry(&mut Vec::new()).unwrap();
        assert_eq!(a.run.outcome, b.run.outcome, "{name}");
        assert_eq!(a.run.output, b.run.output, "{name}");
        assert_eq!(a.exit_status, b.exit_status, "{name}");
        assert_eq!(b.run.stats, CheckStats::default(), "{name}");
    }
}

#[test]
fn runs_are_deterministic() {
    for (name, p) in samples::all() {
        let a = Interpreter::new(&p).unwrap().run_entry(&mut Vec::new()).unwrap();
        let b = Interpreter::new(&p).unwrap().run_entry(&mut Vec::new()).unwrap();
        assert_eq!(a, b, "{name}");
    }
}

#[test]
fn ill_formed_programs_are_refused() {
    let mut p = samples::factorial();
    p.fns[5].decreases.clear();
    assert!(matches!(Interpreter::new(&p), Err(Error::IllFormed(_))));
}

#[test]
fn output_limit() {
    let p = samples::binary_search();
    let interp = Interpreter::new(&p).unwrap().with_limits(Limits { max_output_bytes: 4, ..Limits::default() });
    let r = interp.run_entry(&mut Vec::new()).unwrap();
    assert_eq!(r.run.outcome, Outcome::ResourceLimit(ResourceLimit::Output(4)));
    assert_eq!(r.run.output, b"3\n");
}
