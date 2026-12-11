//! Hand-built Core programs, shared as fixtures by the interpreter, Ukehi and the back end
//! until the front end produces Core (`kotowari/06-bootstrap.md` §4).
//!
//! Every program here is a complete 0.1 binary package: it has an entry `main::main`, and
//! [`crate::validate`] accepts it (this crate's tests check that). The comments above each
//! function give the source it stands for; the Core is what a front end is expected to
//! produce for it, with temporaries numbered in lowering order.
//!
//! | Constructor | Contents | Output of `main` |
//! | --- | --- | --- |
//! | [`binary_search`] | `sorted`, `binary_search(&[u32], u32) -> Option<usize>` with contract, invariants, `decreases`; examples; a test | `3\nnone\n0\n5\nnone\n` |
//! | [`transfer`] | two-balance `transfer(&mut u64, &mut u64, u64) -> bool`; examples; a test | `true\n70\n35\nfalse\n70\n35\nfalse\n70\n18446744073709551614\n` |
//! | [`faults`] | one function per faultable operation, called in range by `main` | see [`FAULTS_OUTPUT`] |
//! | [`factorial`] | direct self-recursion with `decreases` | `1\n120\n2432902008176640000\n` |
//! | [`aggregates`] | structs, arrays (incl. length 0), `Option`, enums, `Move`, `&mut` write-back, a loop | see [`AGGREGATES_OUTPUT`] |
//! | [`binary_op`], [`unary_op`], [`cast_op`] | one operation at one type, for boundary testing | none |
//!
//! The [0.2] samples, listed by [`all_02`] and not by [`all`], are complete binary packages
//! that use the additions of `kotowari/03-core.md` §6:
//!
//! | Constructor | Contents | Output of `main` |
//! | --- | --- | --- |
//! | [`tagged_union`] | enum payloads, `Tag`, `VariantCheck`, `Variant` projections, `Bind` patterns (S2-4) | `0\n7\n5\n2\n` |
//! | [`owned_values`] | `Vec` and `Box` records, `Vec` places, `Drop`, `Unbox` (S2-11) | `2\n4\n9\n` |
//! | [`threads`] | `Spawn`, `task_join`, `WithLock`, mutex and atomic records (S2-14) | `42\n2\n8\n` |
//! | [`shared_value`] | `Shared` records, a read through `Deref` (S2-21) | `5\n` |
//! | [`loop_exits`] | partial functions, `Break`/`Continue`, `RangeCheck` with a range loan, a constant loan | `1\n2\n` |

use crate::build::*;
use makoto_core::*;

fn int(t: IntTy) -> Ty {
    Ty::Int(t)
}

fn opt(t: Ty) -> Ty {
    Ty::Option(Box::new(t))
}

fn slice(t: Ty) -> Ty {
    Ty::Slice(Box::new(t))
}

fn array(t: Ty, n: u32) -> Ty {
    Ty::Array(Box::new(t), n)
}

const U8: IntTy = IntTy::U8;
const U32: IntTy = IntTy::U32;
const U64: IntTy = IntTy::U64;
const USIZE: IntTy = IntTy::Usize;
const I32: IntTy = IntTy::I32;
const I64: IntTy = IntTy::I64;

/// A `print_result(r: Option<usize>) uses io` helper: prints the payload or `none`, then a
/// newline.
fn print_option_usize(pb: &mut ProgramBuilder) -> FnId {
    let print_uint = pb.intrinsic(Intrinsic::PrintUint);
    let print_str_f = pb.intrinsic(Intrinsic::PrintStr);
    let println = pb.intrinsic(Intrinsic::Println);
    let mut f = FnBuilder::new("main", "print_result", Ty::Unit);
    f.uses(Effect::Io);
    let r = f.param("r", opt(int(USIZE)), ParamMode::Value);
    let k = f.local("k", int(USIZE));
    let k64 = f.temp(int(U64));
    pb.add_fn(f.finish(vec![
        switch(
            copy(r),
            vec![
                (
                    Pattern::Some(Some(k)),
                    vec![let_(k64, cast(copy(k), U64)), call(None, print_uint, vec![Arg::Value(copy(k64))])],
                ),
                (Pattern::None, vec![print_str(print_str_f, b"none")]),
            ],
        ),
        call(None, println, vec![]),
        ret_unit(),
    ]))
}

/// Acceptance package #1 (`kotowari/06-bootstrap.md` §4, `kotowari/02-specification.md`
/// §10.1):
///
/// ```text
/// pub spec fn sorted(a: Seq<u32>) -> bool {
///     forall |i in 0..a.len(), j in i..a.len()| a[i] <= a[j]
/// }
///
/// pub fn binary_search(data: &[u32], target: u32) -> Option<usize>
///     requires sorted(data)
///     ensures match result {
///         Some(k) => k < data.len() && data[k] == target,
///         None => forall |i in 0..data.len()| data[i] != target,
///     }
/// {
///     let mut lo: usize = 0;
///     let mut hi: usize = data.len();
///     while lo < hi
///         invariant lo <= hi <= data.len()
///         invariant forall |i in 0..lo| data[i] < target
///         invariant forall |i in hi..data.len()| data[i] > target
///         decreases hi - lo
///     {
///         let mid = lo + (hi - lo) / 2;
///         let v = data[mid];
///         if v < target { lo = mid + 1; }
///         else if v > target { hi = mid; }
///         else { return Some(mid); }
///     }
///     None
/// }
///
/// example binary_search([1, 3, 5], 3) == Some(1);
/// example binary_search([1, 3, 5], 4) != Some(0);
/// example binary_search([], 4) == None;
/// ```
///
/// `sorted` is written with bounded quantifiers so that the reference interpreter can check
/// it by enumeration. `main` searches `[1, 3, 5, 7, 9, 11]` for 7, 4, 1 and 11 and an empty
/// array for 4; `test_search` asserts one result.
pub fn binary_search() -> Program {
    let mut pb = ProgramBuilder::new("search");
    let u32t = int(U32);
    let usize_t = int(USIZE);

    // spec fn sorted
    let mut sf = SpecFnBuilder::new("main", "sorted", Ty::Bool);
    sf.public().sealed();
    let a = sf.param("a", Ty::Seq(Box::new(u32t.clone())));
    let len_a = s_len(sf.var(a));
    let i = sf.range_binder("i", s_int(0), len_a.clone());
    let j = sf.range_binder("j", s_bound(&i), len_a);
    let body = s_forall(
        vec![i.clone(), j.clone()],
        s_le(s_lift(s_index(sf.var(a), s_bound(&i))), s_lift(s_index(sf.var(a), s_bound(&j)))),
    );
    let sorted = pb.add_spec_fn(sf.finish(None, body));

    // fn binary_search
    let mut f = FnBuilder::new("main", "binary_search", opt(usize_t.clone()));
    f.public();
    let data = f.param("data", slice(u32t.clone()), ParamMode::Ref);
    let target = f.param("target", u32t.clone(), ParamMode::Value);
    let vd = s_view(f.var(data));
    f.requires_from(s_call(sorted, vec![vd.clone()], Ty::Bool), ClauseOrigin::SpecFile);
    let k = f.binder("k", usize_t.clone());
    let i = f.range_binder("i", s_int(0), s_len(vd.clone()));
    let ens = s_match(
        f.result(),
        vec![
            (
                SpecPattern::Some(Some(k.clone())),
                s_and(
                    s_lt(s_lift(s_bound(&k)), s_len(vd.clone())),
                    s_eq(s_index(vd.clone(), s_lift(s_bound(&k))), f.var(target)),
                ),
            ),
            (
                SpecPattern::None,
                s_forall(vec![i.clone()], s_ne(s_index(vd.clone(), s_bound(&i)), f.var(target))),
            ),
        ],
    );
    f.ensures_from(ens, ClauseOrigin::SpecFile);

    let lo = f.local_mut("lo", usize_t.clone());
    let t_len = f.temp(usize_t.clone());
    let hi = f.local_mut("hi", usize_t.clone());
    let t_cond = f.temp(Ty::Bool);
    let t_diff = f.temp(usize_t.clone());
    let t_half = f.temp(usize_t.clone());
    let mid = f.local("mid", usize_t.clone());
    let t_idx = f.temp(usize_t.clone());
    let v = f.local("v", u32t.clone());
    let t_lt = f.temp(Ty::Bool);
    let t_next = f.temp(usize_t.clone());
    let t_gt = f.temp(Ty::Bool);
    let t_some = f.temp(opt(usize_t.clone()));
    let t_none = f.temp(opt(usize_t.clone()));

    let (lo_s, hi_s) = (s_lift(f.var(lo)), s_lift(f.var(hi)));
    let inv1 = f.chain(
        lo_s.clone(),
        vec![(SpecBinOp::Le, hi_s.clone()), (SpecBinOp::Le, s_len(vd.clone()))],
    );
    let i2 = f.range_binder("i", s_int(0), lo_s);
    let inv2 = s_forall(
        vec![i2.clone()],
        s_lt(s_lift(s_index(vd.clone(), s_bound(&i2))), s_lift(f.var(target))),
    );
    let i3 = f.range_binder("i", hi_s, s_len(vd.clone()));
    let inv3 = s_forall(
        vec![i3.clone()],
        s_gt(s_lift(s_index(vd.clone(), s_bound(&i3))), s_lift(f.var(target))),
    );
    let measure = s_sub(s_lift(f.var(hi)), s_lift(f.var(lo)));

    let body = vec![
        let_(lo, use_(cint(0, USIZE))),
        let_(t_len, Rvalue::Len(pl(data))),
        let_(hi, use_(copy(t_len))),
        while_(
            vec![let_(t_cond, bin(BinOp::Lt, copy(lo), copy(hi)))],
            copy(t_cond),
            vec![inv1, inv2, inv3],
            vec![measure],
            vec![
                let_(t_diff, bin(BinOp::Sub, copy(hi), copy(lo))),
                let_(t_half, bin(BinOp::Div, copy(t_diff), cint(2, USIZE))),
                let_(mid, bin(BinOp::Add, copy(lo), copy(t_half))),
                bounds_check(t_idx, copy(mid), pl(data)),
                let_(v, Rvalue::Load(pl_index(pl(data), t_idx))),
                let_(t_lt, bin(BinOp::Lt, copy(v), copy(target))),
                if_(
                    copy(t_lt),
                    vec![
                        let_(t_next, bin(BinOp::Add, copy(mid), cint(1, USIZE))),
                        assign(pl(lo), copy(t_next)),
                    ],
                    vec![
                        let_(t_gt, bin(BinOp::Gt, copy(v), copy(target))),
                        if_(
                            copy(t_gt),
                            vec![assign(pl(hi), copy(mid))],
                            vec![let_(t_some, Rvalue::Some(copy(mid))), ret(copy(t_some))],
                        ),
                    ],
                ),
            ],
        ),
        let_(t_none, Rvalue::None),
        ret(copy(t_none)),
    ];
    let bs = pb.add_fn(f.finish(body));

    let print_result = print_option_usize(&mut pb);

    // fn main() uses io
    let mut m = FnBuilder::new("main", "main", Ty::Unit);
    m.uses(Effect::Io);
    let arr = m.local("a", array(u32t.clone(), 6));
    let empty = m.local("e", array(u32t.clone(), 0));
    let mut body = vec![
        let_(arr, Rvalue::Array([1, 3, 5, 7, 9, 11].iter().map(|v| cint(*v, U32)).collect())),
        let_(empty, Rvalue::Array(vec![])),
    ];
    for (root, needle) in [(arr, 7), (arr, 4), (arr, 1), (arr, 11), (empty, 4)] {
        let r = m.temp(opt(usize_t.clone()));
        body.push(call(Some(r), bs, vec![Arg::Shared(pl(root)), Arg::Value(cint(needle, U32))]));
        body.push(call(None, print_result, vec![Arg::Value(copy(r))]));
    }
    body.push(ret_unit());
    let main = pb.add_fn(m.finish(body));
    pb.set_entry(main);

    // #[test] fn test_search() { let a = [2, 4, 6, 8]; let r = binary_search(&a, 6); assert r == Some(2); }
    let mut t = FnBuilder::new("main", "test_search", Ty::Unit);
    t.test();
    let a4 = t.local("a", array(u32t.clone(), 4));
    let r = t.temp(opt(usize_t.clone()));
    let rv = t.local("r", opt(usize_t.clone()));
    let check = s_eq(t.var(rv), s_some(s_mint(2, USIZE)));
    pb.add_fn(t.finish(vec![
        let_(a4, Rvalue::Array([2, 4, 6, 8].iter().map(|v| cint(*v, U32)).collect())),
        call(Some(r), bs, vec![Arg::Shared(pl(a4)), Arg::Value(cint(6, U32))]),
        let_(rv, use_(copy(r))),
        assert_(check),
        ret_unit(),
    ]));

    pb.add_example(
        "main",
        bs,
        vec![ex_arg(s_int_array(U32, &[1, 3, 5])), ex_arg(s_mint(3, U32))],
        Some(s_some(s_mint(1, USIZE))),
        true,
    );
    pb.add_example(
        "main",
        bs,
        vec![ex_arg(s_int_array(U32, &[1, 3, 5])), ex_arg(s_mint(4, U32))],
        Some(s_some(s_mint(0, USIZE))),
        false,
    );
    pb.add_example(
        "main",
        bs,
        vec![ex_arg(s_int_array(U32, &[])), ex_arg(s_mint(4, U32))],
        Some(s_none(usize_t)),
        true,
    );
    pb.finish()
}

/// Acceptance package #2 (`kotowari/06-bootstrap.md` §4, `kotowari/02-specification.md` §3):
///
/// ```text
/// pub fn transfer(from: &mut u64, to: &mut u64, amount: u64) -> bool
///     ensures result ==> from == old(from) - amount && to == old(to) + amount
///     ensures !result ==> from == old(from) && to == old(to)
///     ensures result <==> old(from) >= amount && old(to) + amount <= u64::MAX
///     ensures from + to == old(from) + old(to)
/// {
///     if from < amount { return false; }
///     if to > u64::MAX - amount { return false; }
///     from = from - amount;
///     to = to + amount;
///     true
/// }
///
/// example transfer(100 => 70, 5 => 35, 30) == true;
/// example transfer(100 => 70, 5 => 35, 30) != false;
/// example transfer(10 => 10, 5 => 5, 30) == false;
/// example transfer(100 => 71, 5 => 35, 30) != true;
/// ```
///
/// `main` performs a successful transfer, one with insufficient funds and one whose credit
/// would overflow, printing the result and both balances after each.
pub fn transfer() -> Program {
    let mut pb = ProgramBuilder::new("transfer");
    let u64t = int(U64);
    let mut f = FnBuilder::new("main", "transfer", Ty::Bool);
    f.public();
    let from = f.param("from", u64t.clone(), ParamMode::RefMut);
    let to = f.param("to", u64t.clone(), ParamMode::RefMut);
    let amount = f.param("amount", u64t.clone(), ParamMode::Value);
    let lift = |e: Spec| s_lift(e);
    let ffrom = f.var(from);
    let fto = f.var(to);
    let famount = f.var(amount);
    let res = f.result();
    f.ensures(s_implies(
        res.clone(),
        s_and(
            s_eq(lift(ffrom.clone()), s_sub(lift(s_old(ffrom.clone())), lift(famount.clone()))),
            s_eq(lift(fto.clone()), s_add(lift(s_old(fto.clone())), lift(famount.clone()))),
        ),
    ));
    f.ensures(s_implies(
        s_not(res.clone()),
        s_and(s_eq(ffrom.clone(), s_old(ffrom.clone())), s_eq(fto.clone(), s_old(fto.clone()))),
    ));
    f.ensures(s_iff(
        res,
        s_and(
            s_ge(lift(s_old(ffrom.clone())), lift(famount.clone())),
            s_le(s_add(lift(s_old(fto.clone())), lift(famount.clone())), lift(s_max(U64))),
        ),
    ));
    f.ensures(s_eq(
        s_add(lift(ffrom.clone()), lift(fto.clone())),
        s_add(lift(s_old(ffrom)), lift(s_old(fto))),
    ));
    let t0 = f.temp(Ty::Bool);
    let t1 = f.temp(u64t.clone());
    let t2 = f.temp(Ty::Bool);
    let t3 = f.temp(u64t.clone());
    let t4 = f.temp(u64t.clone());
    let body = vec![
        let_(t0, bin(BinOp::Lt, copy(from), copy(amount))),
        if_(copy(t0), vec![ret(cbool(false))], vec![]),
        let_(t1, bin(BinOp::Sub, cint(IntTy::U64.max(), U64), copy(amount))),
        let_(t2, bin(BinOp::Gt, copy(to), copy(t1))),
        if_(copy(t2), vec![ret(cbool(false))], vec![]),
        let_(t3, bin(BinOp::Sub, copy(from), copy(amount))),
        assign(pl(from), copy(t3)),
        let_(t4, bin(BinOp::Add, copy(to), copy(amount))),
        assign(pl(to), copy(t4)),
        ret(cbool(true)),
    ];
    let tr = pb.add_fn(f.finish(body));

    let print_bool = pb.intrinsic(Intrinsic::PrintBool);
    let print_uint = pb.intrinsic(Intrinsic::PrintUint);
    let println = pb.intrinsic(Intrinsic::Println);
    let mut m = FnBuilder::new("main", "main", Ty::Unit);
    m.uses(Effect::Io);
    let a = m.local_mut("a", u64t.clone());
    let b = m.local_mut("b", u64t.clone());
    let c = m.local_mut("c", u64t.clone());
    let mut body = vec![
        let_(a, use_(cint(100, U64))),
        let_(b, use_(cint(5, U64))),
        let_(c, use_(cint(IntTy::U64.max() - 1, U64))),
    ];
    for (x, y, amt) in [(a, b, 30), (a, b, 1000), (a, c, 10)] {
        let ok = m.temp(Ty::Bool);
        body.push(call(Some(ok), tr, vec![Arg::Mut(pl(x)), Arg::Mut(pl(y)), Arg::Value(cint(amt, U64))]));
        body.push(call(None, print_bool, vec![Arg::Value(copy(ok))]));
        body.push(call(None, println, vec![]));
        body.push(call(None, print_uint, vec![Arg::Value(copy(x))]));
        body.push(call(None, println, vec![]));
        body.push(call(None, print_uint, vec![Arg::Value(copy(y))]));
        body.push(call(None, println, vec![]));
    }
    body.push(ret_unit());
    let main = pb.add_fn(m.finish(body));
    pb.set_entry(main);

    // #[test] fn test_conserves() { let mut x = 50; let mut y = 50; let ok = transfer(&mut x, &mut y, 20);
    //     assert ok; assert x + y == 100; }
    let mut t = FnBuilder::new("main", "test_conserves", Ty::Unit);
    t.test();
    let x = t.local_mut("x", u64t.clone());
    let y = t.local_mut("y", u64t.clone());
    let ok = t.temp(Ty::Bool);
    let okv = t.local("ok", Ty::Bool);
    let a1 = t.var(okv);
    let a2 = s_eq(s_add(s_lift(t.var(x)), s_lift(t.var(y))), s_int(100));
    pb.add_fn(t.finish(vec![
        let_(x, use_(cint(50, U64))),
        let_(y, use_(cint(50, U64))),
        call(Some(ok), tr, vec![Arg::Mut(pl(x)), Arg::Mut(pl(y)), Arg::Value(cint(20, U64))]),
        let_(okv, use_(copy(ok))),
        assert_(a1),
        assert_(a2),
        ret_unit(),
    ]));

    let m64 = |v: i128| s_mint(v, U64);
    pb.add_example(
        "main",
        tr,
        vec![ex_mut(m64(100), m64(70)), ex_mut(m64(5), m64(35)), ex_arg(m64(30))],
        Some(s_bool(true)),
        true,
    );
    pb.add_example(
        "main",
        tr,
        vec![ex_mut(m64(100), m64(70)), ex_mut(m64(5), m64(35)), ex_arg(m64(30))],
        Some(s_bool(false)),
        false,
    );
    pb.add_example(
        "main",
        tr,
        vec![ex_mut(m64(10), m64(10)), ex_mut(m64(5), m64(5)), ex_arg(m64(30))],
        Some(s_bool(false)),
        true,
    );
    pb.add_example(
        "main",
        tr,
        vec![ex_mut(m64(100), m64(71)), ex_mut(m64(5), m64(35)), ex_arg(m64(30))],
        Some(s_bool(true)),
        false,
    );
    pb.finish()
}

/// The output of `main` in [`faults`].
pub const FAULTS_OUTPUT: &[u8] =
    b"7\n-3\n255\n-5\n-3\n1\n16\n8\n2147483648\n-4\n200\n20\n9\n";

/// One function per faultable operation, each the whole body `let t = <op>; return t;` (or
/// the store / `unreachable` statement), with no precondition, so that each can be driven
/// outside its domain:
///
/// | Function | Operation | Fault class at its site |
/// | --- | --- | --- |
/// | `add_i32(a: i32, b: i32) -> i32` | `a + b` | `overflow` |
/// | `sub_i32(a: i32, b: i32) -> i32` | `a - b` | `overflow` |
/// | `mul_u8(a: u8, b: u8) -> u8` | `a * b` | `overflow` |
/// | `neg_i32(a: i32) -> i32` | `-a` | `overflow` |
/// | `div_i32(a: i32, b: i32) -> i32` | `a / b` | `div_zero` |
/// | `rem_i32(a: i32, b: i32) -> i32` | `a % b` | `div_zero` |
/// | `shl_u32(a: u32, k: u32) -> u32` | `a << k` | `shift`, then `overflow` |
/// | `shl_wrap_u32(a: u32, k: u32) -> u32` | `a <<% k` | `shift` |
/// | `shr_i64(a: i64, k: u32) -> i64` | `a >> k` | `shift` |
/// | `cast_i32_u8(a: i32) -> u8` | `a as u8` | `overflow` |
/// | `load_u32(a: &[u32], i: usize) -> u32` | `a[i]` | `bounds` (at the `BoundsCheck`) |
/// | `store_u32(a: &mut [u32], i: usize, v: u32)` | `a[i] = v` | `bounds` (at the `BoundsCheck`) |
/// | `never()` | `unreachable` | `unreachable` |
///
/// `main` calls each (except `never`) in range and prints each result on its own line
/// ([`FAULTS_OUTPUT`]).
pub fn faults() -> Program {
    let mut pb = ProgramBuilder::new("faults");
    let bin_fn = |pb: &mut ProgramBuilder, name: &str, op: BinOp, t: IntTy| -> FnId {
        let mut f = FnBuilder::new("main", name, int(t));
        f.public();
        let a = f.param("a", int(t), ParamMode::Value);
        let rhs_ty = if op.is_shift() { int(U32) } else { int(t) };
        let b = f.param(if op.is_shift() { "k" } else { "b" }, rhs_ty, ParamMode::Value);
        let r = f.temp(int(t));
        pb.add_fn(f.finish(vec![let_(r, bin(op, copy(a), copy(b))), ret(copy(r))]))
    };
    let add = bin_fn(&mut pb, "add_i32", BinOp::Add, I32);
    let sub = bin_fn(&mut pb, "sub_i32", BinOp::Sub, I32);
    let mul = bin_fn(&mut pb, "mul_u8", BinOp::Mul, U8);
    let neg = {
        let mut f = FnBuilder::new("main", "neg_i32", int(I32));
        f.public();
        let a = f.param("a", int(I32), ParamMode::Value);
        let r = f.temp(int(I32));
        pb.add_fn(f.finish(vec![let_(r, un(UnOp::Neg, copy(a))), ret(copy(r))]))
    };
    let div = bin_fn(&mut pb, "div_i32", BinOp::Div, I32);
    let rem = bin_fn(&mut pb, "rem_i32", BinOp::Rem, I32);
    let shl = bin_fn(&mut pb, "shl_u32", BinOp::Shl, U32);
    let shl_wrap = bin_fn(&mut pb, "shl_wrap_u32", BinOp::ShlWrap, U32);
    let shr = bin_fn(&mut pb, "shr_i64", BinOp::Shr, I64);
    let cast_fn = {
        let mut f = FnBuilder::new("main", "cast_i32_u8", int(U8));
        f.public();
        let a = f.param("a", int(I32), ParamMode::Value);
        let r = f.temp(int(U8));
        pb.add_fn(f.finish(vec![let_(r, cast(copy(a), U8)), ret(copy(r))]))
    };
    let load = {
        let mut f = FnBuilder::new("main", "load_u32", int(U32));
        f.public();
        let a = f.param("a", slice(int(U32)), ParamMode::Ref);
        let i = f.param("i", int(USIZE), ParamMode::Value);
        let ci = f.temp(int(USIZE));
        let r = f.temp(int(U32));
        pb.add_fn(f.finish(vec![
            bounds_check(ci, copy(i), pl(a)),
            let_(r, Rvalue::Load(pl_index(pl(a), ci))),
            ret(copy(r)),
        ]))
    };
    let store = {
        let mut f = FnBuilder::new("main", "store_u32", Ty::Unit);
        f.public();
        let a = f.param("a", slice(int(U32)), ParamMode::RefMut);
        let i = f.param("i", int(USIZE), ParamMode::Value);
        let v = f.param("v", int(U32), ParamMode::Value);
        let ci = f.temp(int(USIZE));
        pb.add_fn(f.finish(vec![
            bounds_check(ci, copy(i), pl(a)),
            assign(pl_index(pl(a), ci), copy(v)),
            ret_unit(),
        ]))
    };
    let never = {
        let mut f = FnBuilder::new("main", "never", Ty::Unit);
        f.public();
        pb.add_fn(f.finish(vec![unreachable()]))
    };
    let _ = never;

    let print_int = pb.intrinsic(Intrinsic::PrintInt);
    let print_uint = pb.intrinsic(Intrinsic::PrintUint);
    let println = pb.intrinsic(Intrinsic::Println);
    let mut m = FnBuilder::new("main", "main", Ty::Unit);
    m.uses(Effect::Io);
    let mut body = Vec::new();
    // Print a value of type `t` through print_int (signed) or print_uint (unsigned).
    let emit = |m: &mut FnBuilder, body: &mut Vec<Stmt>, f: FnId, args: Vec<Arg>, t: IntTy| {
        let r = m.temp(int(t));
        body.push(call(Some(r), f, args));
        let (printer, wide) = if t.signed() { (print_int, I64) } else { (print_uint, U64) };
        let w = m.temp(int(wide));
        body.push(let_(w, cast(copy(r), wide)));
        body.push(call(None, printer, vec![Arg::Value(copy(w))]));
        body.push(call(None, println, vec![]));
    };
    let v = |x: i128, t: IntTy| Arg::Value(cint(x, t));
    emit(&mut m, &mut body, add, vec![v(3, I32), v(4, I32)], I32);
    emit(&mut m, &mut body, sub, vec![v(1, I32), v(4, I32)], I32);
    emit(&mut m, &mut body, mul, vec![v(15, U8), v(17, U8)], U8);
    emit(&mut m, &mut body, neg, vec![v(5, I32)], I32);
    emit(&mut m, &mut body, div, vec![v(-7, I32), v(2, I32)], I32);
    emit(&mut m, &mut body, rem, vec![v(7, I32), v(-3, I32)], I32);
    emit(&mut m, &mut body, shl, vec![v(1, U32), v(4, U32)], U32);
    emit(&mut m, &mut body, shl_wrap, vec![v(0x8000_0001, U32), v(3, U32)], U32);
    emit(&mut m, &mut body, shl, vec![v(1, U32), v(31, U32)], U32);
    emit(&mut m, &mut body, shr, vec![v(-7, I64), v(1, U32)], I64);
    emit(&mut m, &mut body, cast_fn, vec![v(200, I32)], U8);
    let arr = m.local_mut("arr", array(int(U32), 3));
    body.push(let_(arr, Rvalue::Array(vec![cint(10, U32), cint(20, U32), cint(30, U32)])));
    emit(&mut m, &mut body, load, vec![Arg::Shared(pl(arr)), v(1, USIZE)], U32);
    body.push(call(None, store, vec![Arg::Mut(pl(arr)), v(2, USIZE), v(9, U32)]));
    emit(&mut m, &mut body, load, vec![Arg::Shared(pl(arr)), v(2, USIZE)], U32);
    body.push(ret_unit());
    let main = pb.add_fn(m.finish(body));
    pb.set_entry(main);
    pb.finish()
}

/// `fn main::op(a: T, b: U) -> R { let t = a <op> b; return t; }` where `U` is `u32` for
/// shifts and `T` otherwise, and `R` is `bool` for comparisons and `T` otherwise; plus an
/// empty `main`. Returns the program and the id of `op`.
pub fn binary_op(op: BinOp, t: IntTy) -> (Program, FnId) {
    let mut pb = ProgramBuilder::new("binary_op");
    let ret_ty = if op.is_comparison() { Ty::Bool } else { int(t) };
    let mut f = FnBuilder::new("main", "op", ret_ty.clone());
    let a = f.param("a", int(t), ParamMode::Value);
    let b = f.param("b", if op.is_shift() { int(U32) } else { int(t) }, ParamMode::Value);
    let r = f.temp(ret_ty);
    let id = pb.add_fn(f.finish(vec![let_(r, bin(op, copy(a), copy(b))), ret(copy(r))]));
    let main = pb.add_fn(FnBuilder::new("main", "main", Ty::Unit).finish(vec![ret_unit()]));
    pb.set_entry(main);
    (pb.finish(), id)
}

/// `fn main::op(a: T) -> T { let t = <op> a; return t; }` (`T` is `bool` for `Not`); plus
/// an empty `main`.
pub fn unary_op(op: UnOp, t: IntTy) -> (Program, FnId) {
    let mut pb = ProgramBuilder::new("unary_op");
    let ty = if op == UnOp::Not { Ty::Bool } else { int(t) };
    let mut f = FnBuilder::new("main", "op", ty.clone());
    let a = f.param("a", ty.clone(), ParamMode::Value);
    let r = f.temp(ty);
    let id = pb.add_fn(f.finish(vec![let_(r, un(op, copy(a))), ret(copy(r))]));
    let main = pb.add_fn(FnBuilder::new("main", "main", Ty::Unit).finish(vec![ret_unit()]));
    pb.set_entry(main);
    (pb.finish(), id)
}

/// `fn main::op(a: F) -> T { let t = a as T; return t; }` (`as%` when `wrapping`); plus an
/// empty `main`.
pub fn cast_op(from: IntTy, to: IntTy, wrapping: bool) -> (Program, FnId) {
    let mut pb = ProgramBuilder::new("cast_op");
    let mut f = FnBuilder::new("main", "op", int(to));
    let a = f.param("a", int(from), ParamMode::Value);
    let r = f.temp(int(to));
    let rv = Rvalue::Cast { arg: copy(a), to, wrapping };
    let id = pb.add_fn(f.finish(vec![let_(r, rv), ret(copy(r))]));
    let main = pb.add_fn(FnBuilder::new("main", "main", Ty::Unit).finish(vec![ret_unit()]));
    pb.set_entry(main);
    (pb.finish(), id)
}

/// Direct self-recursion:
///
/// ```text
/// fn fact(n: u64) -> u64
///     requires n <= 20
///     ensures result >= 1
///     decreases n
/// {
///     if n == 0 { return 1; }
///     let r = fact(n - 1);
///     n * r
/// }
/// fn main() uses io { print_uint(fact(0)); println(); print_uint(fact(5)); println();
///                     print_uint(fact(20)); println(); }
/// ```
pub fn factorial() -> Program {
    let mut pb = ProgramBuilder::new("factorial");
    let u64t = int(U64);
    let fact = pb.reserve_fn();
    let mut f = FnBuilder::new("main", "fact", u64t.clone());
    let n = f.param("n", u64t.clone(), ParamMode::Value);
    f.requires(s_le(s_lift(f.var(n)), s_int(20)));
    f.ensures(s_ge(s_lift(f.result()), s_int(1)));
    f.decreases(s_lift(f.var(n)));
    let c = f.temp(Ty::Bool);
    let m1 = f.temp(u64t.clone());
    let rr = f.temp(u64t.clone());
    let r = f.local("r", u64t.clone());
    let p = f.temp(u64t.clone());
    let body = vec![
        let_(c, bin(BinOp::Eq, copy(n), cint(0, U64))),
        if_(copy(c), vec![ret(cint(1, U64))], vec![]),
        let_(m1, bin(BinOp::Sub, copy(n), cint(1, U64))),
        call(Some(rr), fact, vec![Arg::Value(copy(m1))]),
        let_(r, use_(copy(rr))),
        let_(p, bin(BinOp::Mul, copy(n), copy(r))),
        ret(copy(p)),
    ];
    pb.define_fn(fact, f.finish(body));

    let print_uint = pb.intrinsic(Intrinsic::PrintUint);
    let println = pb.intrinsic(Intrinsic::Println);
    let mut m = FnBuilder::new("main", "main", Ty::Unit);
    m.uses(Effect::Io);
    let mut body = Vec::new();
    for k in [0, 5, 20] {
        let t = m.temp(u64t.clone());
        body.push(call(Some(t), fact, vec![Arg::Value(cint(k, U64))]));
        body.push(call(None, print_uint, vec![Arg::Value(copy(t))]));
        body.push(call(None, println, vec![]));
    }
    body.push(ret_unit());
    let main = pb.add_fn(m.finish(body));
    pb.set_entry(main);
    pb.finish()
}

/// The output of `main` in [`aggregates`].
pub const AGGREGATES_OUTPUT: &[u8] = b"1 10\n7 7\n0\n2\n3\n5 0\n-42\ta\"b\\\x00\xff\n";

/// Aggregates, value semantics and write-back:
///
/// ```text
/// #[derive(Copy)] struct Point { x: i32, y: i32 }
/// struct Buf { data: [u8; 4], fill: u8 }            // not Copy
/// enum Color { Red, Green, Blue }
///
/// fn bump(p: &mut Point) { p.x = p.x + 1; }
/// fn fill(buf: &mut [u8], v: u8) {
///     let mut i: usize = 0;
///     while i < buf.len() invariant i <= buf.len() decreases buf.len() - i
///     { buf[i] = v; i = i + 1; }
/// }
/// fn code(c: Color) -> u8 { match c { Color::Red => 1, Color::Green => 2, _ => 3 } }
/// fn or_zero(o: Option<u8>) -> u8 { match o { Some(x) => x, None => 0 } }
///
/// fn main() -> u8 uses io {
///     let p = Point { x: 0, y: 2 }; let mut q = p; let mut pc = p;
///     bump(&mut pc); bump(&mut q); q.x = q.x + 9;
///     print pc.x, " ", q.x                                       -> "1 10"
///     let zeros = [0u8; 4];
///     let b = Buf { data: zeros, fill: 7 }; let mut b2 = b;      // a move
///     fill(&mut b2.data, b2.fill); print b2.data[0], " ", b2.data[3]  -> "7 7"
///     let z: [u32; 0] = []; print z.len()                        -> "0"
///     print code(Color::Green); print code(Color::Blue)          -> "2", "3"
///     print or_zero(Some(5)), " ", or_zero(None)                 -> "5 0"
///     print_int(-42); print_str("\ta\"b\\\0\xff"); println();
///     return 200;
/// }
/// ```
///
/// (each `print` above is a widening cast and `print_int`/`print_uint`, and each line ends
/// with `println()`)
///
/// `main` returns `200u8`, the process exit status.
pub fn aggregates() -> Program {
    let mut pb = ProgramBuilder::new("aggregates");
    let i32t = int(I32);
    let u8t = int(U8);
    let point = pb.add_struct("main", "Point", &[("x", i32t.clone()), ("y", i32t.clone())], true);
    let buf = pb.add_struct("main", "Buf", &[("data", array(u8t.clone(), 4)), ("fill", u8t.clone())], false);
    let color = pb.add_enum("main", "Color", &["Red", "Green", "Blue"]);
    let print_int = pb.intrinsic(Intrinsic::PrintInt);
    let print_uint = pb.intrinsic(Intrinsic::PrintUint);
    let print_str_f = pb.intrinsic(Intrinsic::PrintStr);
    let println = pb.intrinsic(Intrinsic::Println);

    // fn bump(p: &mut Point) { p.x = p.x + 1; }
    let bump = {
        let mut f = FnBuilder::new("main", "bump", Ty::Unit);
        let p = f.param("p", Ty::Struct(point), ParamMode::RefMut);
        let x = f.temp(i32t.clone());
        let y = f.temp(i32t.clone());
        pb.add_fn(f.finish(vec![
            let_(x, Rvalue::Load(pl_field(p, &[0]))),
            let_(y, bin(BinOp::Add, copy(x), cint(1, I32))),
            assign(pl_field(p, &[0]), copy(y)),
            ret_unit(),
        ]))
    };

    // fn fill(buf: &mut [u8], v: u8)
    let fill = {
        let mut f = FnBuilder::new("main", "fill", Ty::Unit);
        let b = f.param("buf", slice(u8t.clone()), ParamMode::RefMut);
        let v = f.param("v", u8t.clone(), ParamMode::Value);
        let i = f.local_mut("i", int(USIZE));
        let len = f.temp(int(USIZE));
        let c = f.temp(Ty::Bool);
        let ci = f.temp(int(USIZE));
        let next = f.temp(int(USIZE));
        let vb = s_view(f.var(b));
        let inv = s_le(s_lift(f.var(i)), s_len(vb.clone()));
        let measure = s_sub(s_len(vb), s_lift(f.var(i)));
        pb.add_fn(f.finish(vec![
            let_(i, use_(cint(0, USIZE))),
            while_(
                vec![let_(len, Rvalue::Len(pl(b))), let_(c, bin(BinOp::Lt, copy(i), copy(len)))],
                copy(c),
                vec![inv],
                vec![measure],
                vec![
                    bounds_check(ci, copy(i), pl(b)),
                    assign(pl_index(pl(b), ci), copy(v)),
                    let_(next, bin(BinOp::Add, copy(i), cint(1, USIZE))),
                    assign(pl(i), copy(next)),
                ],
            ),
            ret_unit(),
        ]))
    };

    // fn code(c: Color) -> u8
    let code = {
        let mut f = FnBuilder::new("main", "code", u8t.clone());
        let c = f.param("c", Ty::Enum(color), ParamMode::Value);
        pb.add_fn(f.finish(vec![switch(
            copy(c),
            vec![
                (Pattern::Variant(0), vec![ret(cint(1, U8))]),
                (Pattern::Variant(1), vec![ret(cint(2, U8))]),
                (Pattern::Wildcard, vec![ret(cint(3, U8))]),
            ],
        )]))
    };

    // fn or_zero(o: Option<u8>) -> u8
    let or_zero = {
        let mut f = FnBuilder::new("main", "or_zero", u8t.clone());
        let o = f.param("o", opt(u8t.clone()), ParamMode::Value);
        let x = f.local("x", u8t.clone());
        pb.add_fn(f.finish(vec![switch(
            copy(o),
            vec![(Pattern::Some(Some(x)), vec![ret(copy(x))]), (Pattern::None, vec![ret(cint(0, U8))])],
        )]))
    };

    let mut m = FnBuilder::new("main", "main", u8t.clone());
    m.uses(Effect::Io);
    let mut body = Vec::new();
    let space = |body: &mut Vec<Stmt>| body.push(print_str(print_str_f, b" "));
    let nl = |body: &mut Vec<Stmt>| body.push(call(None, println, vec![]));
    let print_i = |m: &mut FnBuilder, body: &mut Vec<Stmt>, op: Operand, t: IntTy| {
        let (printer, wide) = if t.signed() { (print_int, I64) } else { (print_uint, U64) };
        let w = m.temp(int(wide));
        body.push(let_(w, cast(op, wide)));
        body.push(call(None, printer, vec![Arg::Value(copy(w))]));
    };

    // Points: copies do not alias.
    let p = m.local("p", Ty::Struct(point));
    let q = m.local_mut("q", Ty::Struct(point));
    let pc = m.local_mut("pc", Ty::Struct(point));
    let qx = m.temp(i32t.clone());
    let qx9 = m.temp(i32t.clone());
    let px = m.temp(i32t.clone());
    let qx2 = m.temp(i32t.clone());
    body.push(let_(p, Rvalue::Struct { ty: point, fields: vec![cint(0, I32), cint(2, I32)] }));
    body.push(let_(q, use_(copy(p))));
    body.push(let_(pc, use_(copy(p))));
    body.push(call(None, bump, vec![Arg::Mut(pl(pc))]));
    body.push(call(None, bump, vec![Arg::Mut(pl(q))]));
    body.push(let_(qx, Rvalue::Load(pl_field(q, &[0]))));
    body.push(let_(qx9, bin(BinOp::Add, copy(qx), cint(9, I32))));
    body.push(assign(pl_field(q, &[0]), copy(qx9)));
    body.push(let_(px, Rvalue::Load(pl_field(pc, &[0]))));
    print_i(&mut m, &mut body, copy(px), I32);
    space(&mut body);
    body.push(let_(qx2, Rvalue::Load(pl_field(q, &[0]))));
    print_i(&mut m, &mut body, copy(qx2), I32);
    nl(&mut body);

    // Buf: a move, then a fill through a field loan.
    let zeros = m.temp(array(u8t.clone(), 4));
    let b = m.local("b", Ty::Struct(buf));
    let b2 = m.local_mut("b2", Ty::Struct(buf));
    let fillv = m.temp(u8t.clone());
    let i0 = m.temp(int(USIZE));
    let e0 = m.temp(u8t.clone());
    let i3 = m.temp(int(USIZE));
    let e3 = m.temp(u8t.clone());
    body.push(let_(zeros, Rvalue::Repeat { elem: cint(0, U8), len: 4 }));
    body.push(let_(b, Rvalue::Struct { ty: buf, fields: vec![copy(zeros), cint(7, U8)] }));
    body.push(let_(b2, use_(mov(b))));
    body.push(let_(fillv, Rvalue::Load(pl_field(b2, &[1]))));
    body.push(call(None, fill, vec![Arg::Mut(pl_field(b2, &[0])), Arg::Value(copy(fillv))]));
    body.push(bounds_check(i0, cint(0, USIZE), pl_field(b2, &[0])));
    body.push(let_(e0, Rvalue::Load(pl_index(pl_field(b2, &[0]), i0))));
    print_i(&mut m, &mut body, copy(e0), U8);
    space(&mut body);
    body.push(bounds_check(i3, cint(3, USIZE), pl_field(b2, &[0])));
    body.push(let_(e3, Rvalue::Load(pl_index(pl_field(b2, &[0]), i3))));
    print_i(&mut m, &mut body, copy(e3), U8);
    nl(&mut body);

    // A zero-length array.
    let z = m.local("z", array(int(U32), 0));
    let zl = m.temp(int(USIZE));
    body.push(let_(z, Rvalue::Array(vec![])));
    body.push(let_(zl, Rvalue::Len(pl(z))));
    print_i(&mut m, &mut body, copy(zl), USIZE);
    nl(&mut body);

    // Enums.
    for variant in [1u32, 2] {
        let cv = m.temp(Ty::Enum(color));
        let r = m.temp(u8t.clone());
        body.push(let_(cv, Rvalue::Variant { ty: color, index: variant, fields: Vec::new() }));
        body.push(call(Some(r), code, vec![Arg::Value(copy(cv))]));
        print_i(&mut m, &mut body, copy(r), U8);
        nl(&mut body);
    }

    // Options.
    let s5 = m.temp(opt(u8t.clone()));
    let n0 = m.temp(opt(u8t.clone()));
    let r5 = m.temp(u8t.clone());
    let r0 = m.temp(u8t.clone());
    body.push(let_(s5, Rvalue::Some(cint(5, U8))));
    body.push(call(Some(r5), or_zero, vec![Arg::Value(copy(s5))]));
    print_i(&mut m, &mut body, copy(r5), U8);
    space(&mut body);
    body.push(let_(n0, Rvalue::None));
    body.push(call(Some(r0), or_zero, vec![Arg::Value(copy(n0))]));
    print_i(&mut m, &mut body, copy(r0), U8);
    nl(&mut body);

    // Console bytes.
    body.push(call(None, print_int, vec![Arg::Value(cint(-42, I64))]));
    body.push(print_str(print_str_f, b"\ta\"b\\\x00\xff"));
    nl(&mut body);
    body.push(ret(cint(200, U8)));
    let main = pb.add_fn(m.finish(body));
    pb.set_entry(main);
    pb.finish()
}

/// Every sample program with its name, for tests that iterate over all of them.
pub fn all() -> Vec<(&'static str, Program)> {
    vec![
        ("binary_search", binary_search()),
        ("transfer", transfer()),
        ("faults", faults()),
        ("factorial", factorial()),
        ("aggregates", aggregates()),
    ]
}

// ---- [0.2] samples ---------------------------------------------------------------------------
//
// Complete binary packages that use the 0.2 additions to Core (`kotowari/03-core.md` §6).
// They are listed by [`all_02`], not by [`all`], so that consumers which handle only 0.1
// Core keep iterating over [`all`] unchanged. Each comment gives the source, the Core is what
// a front end is expected to produce, and each `*_OUTPUT` constant is the output of `main`.

/// `print_uint(op as u64); println();` for an unsigned integer operand `op`.
fn print_line(m: &mut FnBuilder, body: &mut Vec<Stmt>, pb: &ProgramBuilder, op: Operand) {
    let w = m.temp(int(U64));
    body.push(let_(w, cast(op, U64)));
    body.push(call(None, pb.intrinsic(Intrinsic::PrintUint), vec![Arg::Value(copy(w))]));
    body.push(call(None, pb.intrinsic(Intrinsic::Println), vec![]));
}

/// The output of `main` in [`tagged_union`].
pub const TAGGED_UNION_OUTPUT: &[u8] = b"0\n7\n5\n2\n";

/// [0.2] Enum payloads, `Tag`, `VariantCheck` and binding patterns (S2-4, Core part):
///
/// ```text
/// enum Shape { Empty, Byte(u8), Pair(u8, u8) }
///
/// fn first(s: &Shape) -> u8 {
///     match s { Shape::Byte(v) => *v, Shape::Pair(a, _) => *a, _ => 0 }
/// }
/// fn arity(s: Shape) -> u8 {
///     match s { Shape::Empty => 0, Shape::Byte(_) => 1, Shape::Pair(a, _) => { let _ = a; 2 } }
/// }
/// fn main() uses io {
///     print first(&Shape::Empty); print first(&Shape::Byte(7));      -> "0", "7"
///     print first(&Shape::Pair(5, 9)); print arity(Shape::Pair(5, 9)) -> "5", "2"
/// }
/// ```
///
/// `first` matches through a loan: it switches on `tag(s)` and projects `s.<Byte>.0` after
/// a `VariantCheck` at the head of the arm. `arity` matches a copied scrutinee with
/// `Variant` and `Bind` patterns.
pub fn tagged_union() -> Program {
    let mut pb = ProgramBuilder::new("tagged_union");
    let u8t = int(U8);
    let shape = pb.add_payload_enum("main", "Shape", &[("Empty", vec![]), ("Byte", vec![u8t.clone()]), ("Pair", vec![u8t.clone(), u8t.clone()])]);
    let shape_t = Ty::Enum(shape);

    let mut f = FnBuilder::new("main", "first", u8t.clone());
    let s = f.param("s", shape_t.clone(), ParamMode::Ref);
    let t = f.temp(int(U32));
    let v = f.temp(u8t.clone());
    let a = f.temp(u8t.clone());
    let first = pb.add_fn(f.finish(vec![
        let_(t, tag(pl(s))),
        switch(
            copy(t),
            vec![
                (
                    Pattern::Int("1".into()),
                    vec![variant_check(pl(s), 1), let_(v, Rvalue::Load(pl_payload(pl(s), 1, 0))), ret(copy(v))],
                ),
                (
                    Pattern::Int("2".into()),
                    vec![variant_check(pl(s), 2), let_(a, Rvalue::Load(pl_payload(pl(s), 2, 0))), ret(copy(a))],
                ),
                (Pattern::Wildcard, vec![ret(cint(0, U8))]),
            ],
        ),
    ]));

    let mut f = FnBuilder::new("main", "arity", u8t.clone());
    let s = f.param("s", shape_t.clone(), ParamMode::Value);
    let a = f.local("a", u8t.clone());
    let arity = pb.add_fn(f.finish(vec![switch(
        copy(s),
        vec![
            (Pattern::Variant(0), vec![ret(cint(0, U8))]),
            (Pattern::Bind { variant: 1, binds: vec![None] }, vec![ret(cint(1, U8))]),
            (Pattern::Bind { variant: 2, binds: vec![Some(a), None] }, vec![ret(cint(2, U8))]),
        ],
    )]));

    let mut m = FnBuilder::new("main", "main", Ty::Unit);
    m.uses(Effect::Io);
    let e = m.temp(shape_t.clone());
    let b = m.temp(shape_t.clone());
    let p = m.temp(shape_t.clone());
    let mut body = vec![
        let_(e, variant(shape, 0, vec![])),
        let_(b, variant(shape, 1, vec![cint(7, U8)])),
        let_(p, variant(shape, 2, vec![cint(5, U8), cint(9, U8)])),
    ];
    for x in [e, b, p] {
        let r = m.temp(u8t.clone());
        body.push(call(Some(r), first, vec![Arg::Shared(pl(x))]));
        print_line(&mut m, &mut body, &pb, copy(r));
    }
    let r = m.temp(u8t.clone());
    body.push(call(Some(r), arity, vec![Arg::Value(copy(p))]));
    print_line(&mut m, &mut body, &pb, copy(r));
    body.push(ret_unit());
    let main = pb.add_fn(m.finish(body));
    pb.set_entry(main);
    pb.finish()
}

/// The output of `main` in [`owned_values`].
pub const OWNED_VALUES_OUTPUT: &[u8] = b"2\n4\n9\n";

/// [0.2] Owned heap values, `Drop`, `Vec` places and `Unbox` (S2-11, Core part):
///
/// ```text
/// fn build(n: u8) -> Vec<u8> uses alloc {
///     let mut v = vec_new();
///     if vec_try_reserve(&mut v, 2) { vec_push(&mut v, n); vec_push(&mut v, 0); }
///     v
/// }
/// fn main() uses io, alloc {
///     let v = build(4);
///     print v.len();                                              -> "2"
///     if 0 < v.len() { print v[0]; }                              -> "4"
///     // v dropped here (the front end's drop elaboration)
///     match box_try_new(9u8) { None => print_str("none"), Some(b) => print *b }  -> "9"
/// }
/// ```
///
/// `vec_push` requires `len < cap` (ch. 03 §6.4), hence the reservation. The output is the
/// one where every allocation succeeds. The intrinsic records `box_try_new<u8>`,
/// `vec_new<u8>`, `vec_push<u8>` and `vec_try_reserve<u8>` follow the user functions, sorted
/// by name.
pub fn owned_values() -> Program {
    let mut pb = ProgramBuilder::new("owned_values");
    let u8t = int(U8);
    let vec_u8 = Ty::Vec(Box::new(u8t.clone()));
    let build_fn = pb.reserve_fn();
    let main = pb.reserve_fn();
    let box_new = pb.add_intrinsic_record(Intrinsic::Heap(HeapOp::BoxTryNew), &[u8t.clone()]);
    let vec_new = pb.add_intrinsic_record(Intrinsic::Heap(HeapOp::VecNew), &[u8t.clone()]);
    let vec_push = pb.add_intrinsic_record(Intrinsic::Heap(HeapOp::VecPush), &[u8t.clone()]);
    let reserve = pb.add_intrinsic_record(Intrinsic::Heap(HeapOp::VecTryReserve), &[u8t.clone()]);

    let mut f = FnBuilder::new("main", "build", vec_u8.clone());
    f.uses(Effect::Alloc);
    let n = f.param("n", u8t.clone(), ParamMode::Value);
    let v = f.local_mut("v", vec_u8.clone());
    let t = f.temp(vec_u8.clone());
    let ok = f.temp(Ty::Bool);
    pb.define_fn(
        build_fn,
        f.finish(vec![
            call(Some(t), vec_new, vec![]),
            let_(v, use_(mov(t))),
            call(Some(ok), reserve, vec![Arg::Mut(pl(v)), Arg::Value(cint(2, USIZE))]),
            if_(
                copy(ok),
                vec![
                    call(None, vec_push, vec![Arg::Mut(pl(v)), Arg::Value(copy(n))]),
                    call(None, vec_push, vec![Arg::Mut(pl(v)), Arg::Value(cint(0, U8))]),
                ],
                vec![],
            ),
            ret(mov(v)),
        ]),
    );

    let mut m = FnBuilder::new("main", "main", Ty::Unit);
    m.uses(Effect::Io).uses(Effect::Alloc);
    let v = m.temp(vec_u8.clone());
    let len = m.temp(int(USIZE));
    let some = m.temp(Ty::Bool);
    let i = m.temp(int(USIZE));
    let x = m.temp(u8t.clone());
    let ob = m.temp(opt(Ty::Box(Box::new(u8t.clone()))));
    let b = m.local("b", Ty::Box(Box::new(u8t.clone())));
    let y = m.temp(u8t.clone());
    let mut body = vec![call(Some(v), build_fn, vec![Arg::Value(cint(4, U8))]), let_(len, Rvalue::Len(pl(v)))];
    print_line(&mut m, &mut body, &pb, copy(len));
    body.push(let_(some, bin(BinOp::Lt, cint(0, USIZE), copy(len))));
    let mut read = vec![bounds_check(i, cint(0, USIZE), pl(v)), let_(x, Rvalue::Load(pl_index(pl(v), i)))];
    print_line(&mut m, &mut read, &pb, copy(x));
    body.push(if_(copy(some), read, vec![]));
    body.push(drop_(pl(v)));
    body.push(call(Some(ob), box_new, vec![Arg::Value(cint(9, U8))]));
    let mut some_arm = vec![let_(y, unbox(b))];
    print_line(&mut m, &mut some_arm, &pb, copy(y));
    let none_arm = vec![
        print_str(pb.intrinsic(Intrinsic::PrintStr), b"none"),
        call(None, pb.intrinsic(Intrinsic::Println), vec![]),
    ];
    body.push(switch(mov(ob), vec![(Pattern::None, none_arm), (Pattern::Bind { variant: 1, binds: vec![Some(b)] }, some_arm)]));
    body.push(ret_unit());
    pb.define_fn(main, m.finish(body));
    pb.set_entry(main);
    pb.finish()
}

/// The output of `main` in [`threads`].
pub const THREADS_OUTPUT: &[u8] = b"42\n2\n8\n";

/// [0.2] Tasks, locks and atomics (S2-14, Core part):
///
/// ```text
/// fn double(x: u8) -> u8 { x.wrapping_add(x) }
/// fn bump(c: &mut u32) { *c = c.wrapping_add(1); }
/// fn main() uses io, alloc, thread {
///     match spawn double(21) { None => print_str("no task"), Some(t) => print task_join(t) }  -> "42"
///     let m = mutex_new(0u32);
///     with_lock(&m, bump); with_lock(&m, bump);
///     print mutex_into_inner(m);                                                -> "2"
///     let a = atomic_new(5u32); atomic_fetch_add_wrap(&a, 3);
///     print atomic_into_inner(a);                                               -> "8"
/// }
/// ```
pub fn threads() -> Program {
    let mut pb = ProgramBuilder::new("threads");
    let u8t = int(U8);
    let u32t = int(U32);
    let double = pb.reserve_fn();
    let bump = pb.reserve_fn();
    let main = pb.reserve_fn();
    let fetch_add = pb.add_intrinsic_record(Intrinsic::Sync(SyncOp::AtomicFetchAddWrap), &[u32t.clone()]);
    let atomic_into = pb.add_intrinsic_record(Intrinsic::Sync(SyncOp::AtomicIntoInner), &[u32t.clone()]);
    let atomic_new = pb.add_intrinsic_record(Intrinsic::Sync(SyncOp::AtomicNew), &[u32t.clone()]);
    let mutex_into = pb.add_intrinsic_record(Intrinsic::Sync(SyncOp::MutexIntoInner), &[u32t.clone()]);
    let mutex_new = pb.add_intrinsic_record(Intrinsic::Sync(SyncOp::MutexNew), &[u32t.clone()]);
    let join = pb.add_intrinsic_record(Intrinsic::Sync(SyncOp::TaskJoin), &[u8t.clone()]);

    let mut f = FnBuilder::new("main", "double", u8t.clone());
    let x = f.param("x", u8t.clone(), ParamMode::Value);
    let d = f.temp(u8t.clone());
    pb.define_fn(double, f.finish(vec![let_(d, bin(BinOp::AddWrap, copy(x), copy(x))), ret(copy(d))]));

    let mut f = FnBuilder::new("main", "bump", Ty::Unit);
    let c = f.param("c", u32t.clone(), ParamMode::RefMut);
    let old = f.temp(u32t.clone());
    let new = f.temp(u32t.clone());
    pb.define_fn(
        bump,
        f.finish(vec![
            let_(old, Rvalue::Load(pl(c))),
            let_(new, bin(BinOp::AddWrap, copy(old), cint(1, U32))),
            assign(pl(c), copy(new)),
            ret_unit(),
        ]),
    );

    let mut m = FnBuilder::new("main", "main", Ty::Unit);
    m.uses(Effect::Io).uses(Effect::Alloc).uses(Effect::Thread);
    let h = m.temp(opt(Ty::Task(Box::new(u8t.clone()))));
    let t = m.local("t", Ty::Task(Box::new(u8t.clone())));
    let r = m.temp(u8t.clone());
    let mx = m.temp(Ty::Mutex(Box::new(u32t.clone())));
    let n = m.temp(u32t.clone());
    let a = m.temp(Ty::Atomic(Box::new(u32t.clone())));
    let prev = m.temp(u32t.clone());
    let k = m.temp(u32t.clone());
    let mut body = vec![spawn(h, double, vec![cint(21, U8)])];
    let mut joined = vec![call(Some(r), join, vec![Arg::Value(mov(t))])];
    print_line(&mut m, &mut joined, &pb, copy(r));
    let none_arm = vec![
        print_str(pb.intrinsic(Intrinsic::PrintStr), b"no task"),
        call(None, pb.intrinsic(Intrinsic::Println), vec![]),
    ];
    body.push(switch(mov(h), vec![(Pattern::None, none_arm), (Pattern::Bind { variant: 1, binds: vec![Some(t)] }, joined)]));
    body.push(call(Some(mx), mutex_new, vec![Arg::Value(cint(0, U32))]));
    body.push(with_lock(None, pl(mx), bump, vec![]));
    body.push(with_lock(None, pl(mx), bump, vec![]));
    body.push(call(Some(n), mutex_into, vec![Arg::Value(mov(mx))]));
    print_line(&mut m, &mut body, &pb, copy(n));
    body.push(call(Some(a), atomic_new, vec![Arg::Value(cint(5, U32))]));
    body.push(call(Some(prev), fetch_add, vec![Arg::Shared(pl(a)), Arg::Value(cint(3, U32))]));
    body.push(call(Some(k), atomic_into, vec![Arg::Value(mov(a))]));
    print_line(&mut m, &mut body, &pb, copy(k));
    body.push(ret_unit());
    pb.define_fn(main, m.finish(body));
    pb.set_entry(main);
    pb.finish()
}

/// The output of `main` in [`shared_value`].
pub const SHARED_VALUE_OUTPUT: &[u8] = b"5\n";

/// [0.2] A `Shared` value read through `Deref` (S2-21, Core part):
///
/// ```text
/// fn read(s: &Shared<u8>) -> u8 { **s }
/// fn main() uses io, alloc {
///     match shared_try_new(5u8) {
///         None => print_str("none"),
///         Some(s) => { let c = shared_clone(&s); print read(&c); }  -> "5"   // c, s dropped
///     }
/// }
/// ```
pub fn shared_value() -> Program {
    let mut pb = ProgramBuilder::new("shared_value");
    let u8t = int(U8);
    let shared_u8 = Ty::Shared(Box::new(u8t.clone()));
    let read = pb.reserve_fn();
    let main = pb.reserve_fn();
    let clone = pb.add_intrinsic_record(Intrinsic::Heap(HeapOp::SharedClone), &[u8t.clone()]);
    let new = pb.add_intrinsic_record(Intrinsic::Heap(HeapOp::SharedTryNew), &[u8t.clone()]);

    let mut f = FnBuilder::new("main", "read", u8t.clone());
    let s = f.param("s", shared_u8.clone(), ParamMode::Ref);
    let v = f.temp(u8t.clone());
    pb.define_fn(read, f.finish(vec![let_(v, Rvalue::Load(pl_deref(pl(s)))), ret(copy(v))]));

    let mut m = FnBuilder::new("main", "main", Ty::Unit);
    m.uses(Effect::Io).uses(Effect::Alloc);
    let o = m.temp(opt(shared_u8.clone()));
    let s = m.local("s", shared_u8.clone());
    let c = m.temp(shared_u8.clone());
    let r = m.temp(u8t.clone());
    let mut some_arm = vec![call(Some(c), clone, vec![Arg::Shared(pl(s))]), call(Some(r), read, vec![Arg::Shared(pl(c))])];
    print_line(&mut m, &mut some_arm, &pb, copy(r));
    some_arm.push(drop_(pl(c)));
    some_arm.push(drop_(pl(s)));
    let none_arm = vec![
        print_str(pb.intrinsic(Intrinsic::PrintStr), b"none"),
        call(None, pb.intrinsic(Intrinsic::Println), vec![]),
    ];
    let body = vec![
        call(Some(o), new, vec![Arg::Value(cint(5, U8))]),
        switch(mov(o), vec![(Pattern::None, none_arm), (Pattern::Bind { variant: 1, binds: vec![Some(s)] }, some_arm)]),
        ret_unit(),
    ];
    pb.define_fn(main, m.finish(body));
    pb.set_entry(main);
    pb.finish()
}

/// The output of `main` in [`loop_exits`].
pub const LOOP_EXITS_OUTPUT: &[u8] = b"1\n2\n";

/// [0.2] Partial functions, `Break`/`Continue`, `RangeCheck` with a range loan, and a
/// constant loan:
///
/// ```text
/// const K: [u8; 2] = [5, 6];
/// partial fn nonzero_prefix(a: &[u8]) -> usize {
///     let mut i: usize = 0;
///     while true {
///         if i >= a.len() { break; }
///         if a[i] == 0 { break; }
///         i = i + 1;
///         continue;
///     }
///     i
/// }
/// partial fn main() uses io {
///     let a = [3u8, 1, 0, 2];
///     print nonzero_prefix(&a[1..4]);   -> "1"
///     print nonzero_prefix(&K);         -> "2"
/// }
/// ```
pub fn loop_exits() -> Program {
    let mut pb = ProgramBuilder::new("loop_exits");
    let u8t = int(U8);
    let usize_t = int(USIZE);
    let k = pb.add_const("main", "K", array(u8t.clone(), 2), s_int_array(U8, &[5, 6]));

    let mut f = FnBuilder::new("main", "nonzero_prefix", usize_t.clone());
    f.partial();
    let a = f.param("a", slice(u8t.clone()), ParamMode::Ref);
    let i = f.local_mut("i", usize_t.clone());
    let n = f.temp(usize_t.clone());
    let done = f.temp(Ty::Bool);
    let j = f.temp(usize_t.clone());
    let x = f.temp(u8t.clone());
    let zero = f.temp(Ty::Bool);
    let i1 = f.temp(usize_t.clone());
    let lp = while_(
        vec![],
        cbool(true),
        vec![],
        vec![],
        vec![
            let_(n, Rvalue::Len(pl(a))),
            let_(done, bin(BinOp::Ge, copy(i), copy(n))),
            if_(copy(done), vec![break_(0)], vec![]),
            bounds_check(j, copy(i), pl(a)),
            let_(x, Rvalue::Load(pl_index(pl(a), j))),
            let_(zero, bin(BinOp::Eq, copy(x), cint(0, U8))),
            if_(copy(zero), vec![break_(0)], vec![]),
            let_(i1, bin(BinOp::Add, copy(i), cint(1, USIZE))),
            assign(pl(i), copy(i1)),
            continue_(0),
        ],
    );
    let prefix = pb.add_fn(f.finish(vec![let_(i, use_(cint(0, USIZE))), lp, ret(copy(i))]));

    let mut m = FnBuilder::new("main", "main", Ty::Unit);
    m.partial();
    m.uses(Effect::Io);
    let arr = m.local("a", array(u8t.clone(), 4));
    let lo = m.temp(usize_t.clone());
    let hi = m.temp(usize_t.clone());
    let r1 = m.temp(usize_t.clone());
    let r2 = m.temp(usize_t.clone());
    let mut body = vec![
        let_(arr, Rvalue::Array(vec![cint(3, U8), cint(1, U8), cint(0, U8), cint(2, U8)])),
        range_check(pl(arr), cint(1, USIZE), cint(4, USIZE), lo, hi),
        call(Some(r1), prefix, vec![Arg::Shared(pl_range(pl(arr), lo, hi))]),
    ];
    print_line(&mut m, &mut body, &pb, copy(r1));
    body.push(call(Some(r2), prefix, vec![Arg::Const(k as u32)]));
    print_line(&mut m, &mut body, &pb, copy(r2));
    body.push(ret_unit());
    let main = pb.add_fn(m.finish(body));
    pb.set_entry(main);
    pb.finish()
}

/// Every [0.2] sample program with its name and the output of its `main`. Consumers that
/// handle 0.2 Core iterate over these; [`all`] stays 0.1-only.
pub fn all_02() -> Vec<(&'static str, Program, &'static [u8])> {
    vec![
        ("tagged_union", tagged_union(), TAGGED_UNION_OUTPUT),
        ("owned_values", owned_values(), OWNED_VALUES_OUTPUT),
        ("threads", threads(), THREADS_OUTPUT),
        ("shared_value", shared_value(), SHARED_VALUE_OUTPUT),
        ("loop_exits", loop_exits(), LOOP_EXITS_OUTPUT),
    ]
}
