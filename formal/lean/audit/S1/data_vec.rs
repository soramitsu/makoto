//! Vectors and loans from outside through the real validator and interpreter:
//! the operations that need no allocation, loans of vectors, of their elements
//! and of ranges, checks whose vector changes its length, and entry functions
//! that borrow. The record format is that of `data_call.rs`.

use makoto_core::*;
use makoto_interp::Value;
use makoto_validate::build::*;
use std::{collections::HashMap, env, path::Path, sync::OnceLock};

#[allow(dead_code)]
#[path = "data_call.rs"]
mod calls;
use calls::*;

fn list(t: Ty) -> Ty {
    Ty::Vec(Box::new(t))
}
fn slice(t: Ty) -> Ty {
    Ty::Slice(Box::new(t))
}
fn size() -> Ty {
    Size.ty()
}
fn num(n: i128) -> Operand {
    cint(n, IntTy::Usize)
}

/// The operations of the experiment, for elements of each kind.
const ELEMENTS: [K; 3] = [Byte, Opt, Cell];
const OPS: [HeapOp; 11] = [
    HeapOp::VecNew, HeapOp::VecPush, HeapOp::VecPop, HeapOp::VecInsert, HeapOp::VecRemove, HeapOp::VecSwapRemove,
    HeapOp::VecTruncate, HeapOp::VecReverse, HeapOp::VecCapacity, HeapOp::SliceSwap, HeapOp::VecExtendFromSlice,
];
/// The operations with a published contract. Ukehi refuses the others.
const PUBLISHED: [HeapOp; 7] = [
    HeapOp::VecNew, HeapOp::VecPush, HeapOp::VecRemove, HeapOp::VecCapacity, HeapOp::SliceSwap, HeapOp::VecExtendFromSlice,
    HeapOp::MemReplace,
];
/// The clauses of `std/intrinsics.spec.mkt`.
fn contract(f: &mut Func) {
    let Some(Intrinsic::Heap(op)) = f.intrinsic else { return };
    let span = f.span;
    let ty = |k: usize| f.locals[k].ty.clone();
    let (at, word) = (|k: usize| s_local(LocalId(k as u32), ty(k)), |k: usize| s_lift(s_local(LocalId(k as u32), ty(k))));
    let math = |kind: SpecKind| Spec { kind, ty: Ty::MathInt, span };
    let cap = |x: Spec| math(SpecKind::Capacity(Box::new(x)));
    let view = |x: Spec| {
        let (Ty::Vec(t) | Ty::Slice(t)) = &x.ty else { panic!("no elements: {:?}", x.ty) };
        let ty = Ty::Seq(t.clone());
        Spec { kind: SpecKind::View(Box::new(x)), ty, span }
    };
    let (mut pre, mut post) = (vec![], vec![]);
    let stable = || s_eq(cap(at(0)), cap(s_old(at(0))));
    match op {
        HeapOp::VecNew => {
            let Ty::Vec(t) = &f.ret else { panic!() };
            post = vec![s_eq(view(s_result(f.ret.clone())), s_empty((**t).clone())), s_eq(cap(s_result(f.ret.clone())), s_int(0))];
        }
        HeapOp::VecPush => {
            pre.push(s_lt(s_len(view(at(0))), cap(at(0))));
            post = vec![s_eq(view(at(0)), s_push(view(s_old(at(0))), at(1))), stable()];
        }
        HeapOp::VecExtendFromSlice => {
            pre.push(s_le(s_add(s_len(view(at(0))), s_len(view(at(1)))), cap(at(0))));
            post = vec![s_eq(view(at(0)), s_concat(view(s_old(at(0))), view(at(1)))), stable()];
        }
        HeapOp::VecRemove => {
            let old = || view(s_old(at(0)));
            pre.push(s_lt(word(1), s_len(view(at(0)))));
            let ends = [s_subrange(old(), s_int(0), word(1)), s_subrange(old(), s_add(word(1), s_int(1)), s_len(old()))];
            let [left, right] = ends;
            post = vec![s_eq(s_result(f.ret.clone()), s_index(old(), word(1))), s_eq(view(at(0)), s_concat(left, right)), stable()];
        }
        HeapOp::VecCapacity => post.push(s_eq(s_lift(s_result(size())), cap(at(0)))),
        HeapOp::SliceSwap => {
            let old = || view(s_old(at(0)));
            pre = vec![s_lt(word(1), s_len(view(at(0)))), s_lt(word(2), s_len(view(at(0))))];
            let one = s_update(old(), word(1), s_index(old(), word(2)));
            post = vec![s_eq(s_len(view(at(0))), s_len(old())), s_eq(view(at(0)), s_update(one, word(2), s_index(old(), word(1))))];
        }
        HeapOp::MemReplace => post = vec![s_eq(s_result(ty(0)), s_old(at(0))), s_eq(at(0), at(1))],
        _ => return,
    }
    let clause = |prop: Spec| Clause { prop, origin: ClauseOrigin::Intrinsic, span };
    let (pre, post) = (pre.into_iter().map(clause).collect(), post.into_iter().map(clause).collect());
    (f.requires, f.ensures) = (pre, post);
}
fn kit() -> Vec<Func> {
    let mut b = types();
    for k in ELEMENTS {
        for op in OPS {
            if op != HeapOp::VecExtendFromSlice || k.plain() {
                b.add_intrinsic_record(Intrinsic::Heap(op), &[k.ty()]);
            }
        }
        for op in [HeapOp::MemReplace, HeapOp::MemSwap] {
            b.add_intrinsic_record(Intrinsic::Heap(op), &[k.ty()]);
            b.add_intrinsic_record(Intrinsic::Heap(op), &[list(k.ty())]);
        }
    }
    let mut all = b.finish().fns;
    all.iter_mut().for_each(contract);
    all
}
/// The operation with these parameter types.
fn heap(op: HeapOp, t: &Ty) -> u32 {
    static ALL: OnceLock<HashMap<(HeapOp, Vec<Ty>, Ty), u32>> = OnceLock::new();
    let all = ALL.get_or_init(|| {
        let row = |(k, f): (usize, &Func)| match f.intrinsic {
            Some(Intrinsic::Heap(op)) => Some(((op, f.locals.iter().map(|l| l.ty.clone()).collect(), f.ret.clone()), k as u32)),
            _ => None,
        };
        OPERATIONS.get().unwrap().iter().enumerate().filter_map(row).collect()
    });
    let sig = op.signature(std::slice::from_ref(t)).unwrap();
    KIT + all[&(op, sig.params.into_iter().map(|p| p.ty).collect(), sig.ret)]
}
fn run(dst: Option<LocalId>, op: HeapOp, t: &Ty, args: Vec<Arg>) -> Stmt {
    go(dst, heap(op, t), args)
}
fn val(o: Operand) -> Arg {
    Arg::Value(o)
}

fn spot(f: &mut FnBuilder, code: &mut Block, p: Place, i: Operand) -> Place {
    let t = f.temp(size());
    code.push(bounds_check(t, i, p.clone()));
    pl_index(p, t)
}
fn cut(f: &mut FnBuilder, code: &mut Block, p: Place, lo: Operand, hi: Operand) -> Place {
    let (a, b) = (f.temp(size()), f.temp(size()));
    code.push(range_check(p.clone(), lo, hi, a, b));
    pl_range(p, a, b)
}
fn length(f: &mut FnBuilder, code: &mut Block, p: Place) -> LocalId {
    let n = f.temp(size());
    code.push(let_(n, Rvalue::Len(p)));
    n
}
/// Whether the vector has room for `more` elements.
fn room(f: &mut FnBuilder, code: &mut Block, t: &Ty, p: &Place, more: Operand) -> LocalId {
    let n = length(f, code, p.clone());
    let (sum, cap, ok) = (f.temp(size()), f.temp(size()), f.temp(Ty::Bool));
    code.push(let_(sum, bin(BinOp::Add, copy(n), more)));
    code.push(run(Some(cap), HeapOp::VecCapacity, t, vec![Arg::Shared(p.clone())]));
    code.push(let_(ok, bin(BinOp::Le, copy(sum), copy(cap))));
    ok
}

// Directed programs.

struct Vectors<'a> {
    folder: &'a Path,
}

/// The locals of a caller: two vectors of optional boxes, a spare element, and two sizes.
struct Own {
    v: LocalId,
    w: LocalId,
    x: LocalId,
    n: Vec<LocalId>,
}

fn stock(n: i128, len: usize, cap: u64) -> Value {
    Value::Vec((0..len as i128).map(|k| if k % 3 == 2 { none() } else { some(held(n + k)) }).collect(), cap)
}
/// Vectors of three and of one element with all pairs of sizes up to four.
fn rows() -> Vec<Vec<Value>> {
    let all = (0..5).flat_map(|a| (0..5).map(move |b| (a, b)));
    all.map(|(a, b)| vec![stock(10, 3, 3 + (a % 2) as u64), stock(20, 1, 1 + (b % 2) as u64), some(held(30)), at(a), at(b)]).collect()
}
/// Returns the first vector, and drops what `mid` does not use.
fn owner_of(uses: (bool, bool), mid: impl FnOnce(&mut FnBuilder, &Own) -> Block) -> Func {
    let t = list(Opt.ty());
    func(0, &[(t.clone(), V), (t.clone(), V), (Opt.ty(), V), (size(), V), (size(), V)], t.clone(), |f, p| {
        let (v, w, x) = (f.local_mut("v", t.clone()), f.local_mut("w", t), f.local_mut("x", Opt.ty()));
        let mut code = vec![let_(v, use_(mov(p[0]))), let_(w, use_(mov(p[1]))), let_(x, use_(mov(p[2])))];
        code.extend(mid(f, &Own { v, w, x, n: p[3..].to_vec() }));
        if !uses.0 {
            code.push(drop_(pl(w)));
        }
        if !uses.1 {
            code.push(drop_(pl(x)));
        }
        code.push(ret(mov(v)));
        code
    })
}
const NEITHER: (bool, bool) = (false, false);

impl Vectors<'_> {
    fn put(&self, name: &str, rows: Vec<Vec<Value>>, fns: Vec<Func>) {
        let mut batch = Batch::new(self.folder, &format!("case_{name}"), types);
        batch.add(Group { fns, depth: 4, rows });
        batch.write();
    }
    fn operations(&self) {
        let e = &Opt.ty();
        self.put("push_checked", rows(), vec![owner_of((false, true), |f, o| {
            let mut code = vec![];
            let ok = room(f, &mut code, e, &pl(o.v), num(1));
            code.push(if_(copy(ok), vec![run(None, HeapOp::VecPush, e, vec![lend(o.v), give(o.x)])], vec![drop_(pl(o.x))]));
            code
        })]);
        self.put("push_blind", rows(), vec![owner_of((false, true), |_, o| vec![run(None, HeapOp::VecPush, e, vec![lend(o.v), give(o.x)])])]);
        self.put("push_moved", rows(), vec![owner_of(NEITHER, |_, o| vec![run(None, HeapOp::VecPush, e, vec![lend(o.v), give(o.x)])])]);
        self.put("insert_blind", rows(), vec![owner_of((false, true), |_, o| {
            vec![run(None, HeapOp::VecInsert, e, vec![lend(o.v), same(o.n[0]), give(o.x)])]
        })]);
        self.put("pop", rows(), vec![owner_of(NEITHER, |f, o| {
            let t = f.temp(maybe(e.clone()));
            vec![run(Some(t), HeapOp::VecPop, e, vec![lend(o.v)]), drop_(pl(t))]
        })]);
        self.put("pop_lost", rows(), vec![owner_of(NEITHER, |f, o| {
            let t = f.temp(maybe(e.clone()));
            vec![run(Some(t), HeapOp::VecPop, e, vec![lend(o.v)])]
        })]);
        for (name, op) in [("remove", HeapOp::VecRemove), ("swap_remove", HeapOp::VecSwapRemove)] {
            for own in [true, false] {
                self.put(&format!("{name}_{}", if own { "checked" } else { "other" }), rows(), vec![owner_of(NEITHER, |f, o| {
                    let (i, t) = (f.temp(size()), f.temp(e.clone()));
                    vec![
                        bounds_check(i, copy(o.n[0]), pl(if own { o.v } else { o.w })),
                        run(Some(t), op, e, vec![lend(o.v), same(i)]),
                        drop_(pl(t)),
                    ]
                })]);
            }
        }
        self.put("truncate", rows(), vec![owner_of(NEITHER, |_, o| vec![run(None, HeapOp::VecTruncate, e, vec![lend(o.v), same(o.n[0])])])]);
        self.put("reverse", rows(), vec![owner_of(NEITHER, |_, o| vec![run(None, HeapOp::VecReverse, e, vec![lend(o.v)])])]);
        self.put("reverse_range", rows(), vec![owner_of(NEITHER, |f, o| {
            let mut code = vec![];
            let p = cut(f, &mut code, pl(o.v), copy(o.n[0]), copy(o.n[1]));
            code.push(run(None, HeapOp::VecReverse, e, vec![Arg::Mut(p)]));
            code
        })]);
        self.put("swap_blind", rows(), vec![owner_of(NEITHER, |_, o| {
            vec![run(None, HeapOp::SliceSwap, e, vec![lend(o.v), same(o.n[0]), same(o.n[1])])]
        })]);
        self.put("replace", rows(), vec![owner_of((true, false), |f, o| {
            let t = f.temp(list(e.clone()));
            vec![run(Some(t), HeapOp::MemReplace, &list(e.clone()), vec![lend(o.v), give(o.w)]), drop_(pl(t))]
        })]);
        self.put("exchange", rows(), vec![owner_of(NEITHER, |_, o| {
            vec![run(None, HeapOp::MemSwap, &list(e.clone()), vec![lend(o.v), lend(o.w)])]
        })]);
        self.put("exchange_itself", rows(), vec![owner_of(NEITHER, |_, o| {
            vec![run(None, HeapOp::MemSwap, &list(e.clone()), vec![lend(o.v), lend(o.v)])]
        })]);
        self.put("exchange_elements", rows(), vec![owner_of(NEITHER, |f, o| {
            let mut code = vec![];
            let (a, b) = (spot(f, &mut code, pl(o.v), copy(o.n[0])), spot(f, &mut code, pl(o.v), copy(o.n[1])));
            code.push(run(None, HeapOp::MemSwap, e, vec![Arg::Mut(a), Arg::Mut(b)]));
            code
        })]);
        self.put("emptied", rows(), vec![owner_of(NEITHER, |f, o| {
            let t = f.temp(list(e.clone()));
            vec![run(Some(t), HeapOp::VecNew, e, vec![]), drop_(pl(o.v)), assign(pl(o.v), mov(t))]
        })]);
        self.put("overwritten", rows(), vec![owner_of(NEITHER, |f, o| {
            let t = f.temp(list(e.clone()));
            vec![run(Some(t), HeapOp::VecNew, e, vec![]), assign(pl(o.v), mov(t))]
        })]);
        self.put("kept", rows(), vec![owner_of((true, false), |_, _| vec![])]);
        self.put("moved_element", rows(), vec![owner_of(NEITHER, |f, o| {
            let mut code = vec![];
            let p = spot(f, &mut code, pl(o.v), copy(o.n[0]));
            code.push(drop_(p));
            code
        })]);
        let bytes = |n: i128, len: usize, cap| Value::Vec((0..len as i128).map(|k| u(n + k)).collect(), cap);
        let b = &byte();
        let rows = (0..5).map(|n| vec![bytes(1, 2, 3), bytes(5, 3, 3), at(n)]).collect();
        self.put("extend", rows, vec![func(0, &[(list(byte()), V), (list(byte()), V), (size(), V)], list(byte()), |f, p| {
            let v = f.local_mut("v", list(byte()));
            let mut code = vec![let_(v, use_(mov(p[0])))];
            let part = cut(f, &mut code, pl(p[1]), num(0), copy(p[2]));
            code.push(run(None, HeapOp::VecExtendFromSlice, b, vec![lend(v), Arg::Shared(part)]));
            code.extend([drop_(pl(p[1])), ret(mov(v))]);
            code
        })]);
    }

    /// A check of the first vector, `mid`, and then a use of the checked part.
    fn stale(&self) {
        let e = &Opt.ty();
        type Mid = fn(&mut FnBuilder, &Own) -> Block;
        // The vector becomes another one, with or without a new check.
        let another: Mid = |_, o| vec![drop_(pl(o.v)), assign(pl(o.v), mov(o.w))];
        let again: Mid = |f, o| {
            let t = f.temp(size());
            vec![drop_(pl(o.v)), assign(pl(o.v), mov(o.w)), bounds_check(t, num(0), pl(o.v))]
        };
        let same_again: Mid = |f, o| {
            let t = f.temp(size());
            vec![drop_(pl(o.v)), assign(pl(o.v), mov(o.w)), bounds_check(t, copy(o.n[0]), pl(o.v))]
        };
        let replaced: Mid = |f, o| {
            let t = f.temp(list(Opt.ty()));
            vec![run(Some(t), HeapOp::MemReplace, &list(Opt.ty()), vec![lend(o.v), give(o.w)]), drop_(pl(t))]
        };
        let shorter: Mid = |_, o| vec![run(None, HeapOp::VecTruncate, &Opt.ty(), vec![lend(o.v), same(o.n[1])])];
        let popped: Mid = |f, o| {
            let t = f.temp(maybe(Opt.ty()));
            vec![run(Some(t), HeapOp::VecPop, &Opt.ty(), vec![lend(o.v)]), drop_(pl(t))]
        };
        let callee: Mid = |_, o| vec![go(None, 1, vec![lend(o.v), same(o.n[1])])];
        let elements: Mid = |_, o| vec![go(None, 2, vec![lend(o.v)])];
        let looked: Mid = |_, o| vec![go(None, 3, vec![look(o.v)])];
        let element: Mid = |f, o| {
            let mut code = vec![];
            let p = spot(f, &mut code, pl(o.v), copy(o.n[1]));
            code.push(run(None, HeapOp::MemSwap, &Opt.ty(), vec![Arg::Mut(p), lend(o.x)]));
            code
        };
        let mids: [(&str, bool, Mid); 10] = [
            ("another", true, another), ("again", true, again), ("same_again", true, same_again), ("replaced", true, replaced),
            ("shorter", false, shorter), ("popped", false, popped), ("callee", false, callee), ("elements", false, elements),
            ("looked", false, looked), ("element", false, element),
        ];
        let callees = || vec![
            func(1, &[(list(e.clone()), W), (size(), V)], Ty::Unit, |_, x| {
                vec![run(None, HeapOp::VecTruncate, e, vec![lend(x[0]), same(x[1])]), ret_unit()]
            }),
            func(2, &[(slice(e.clone()), W)], Ty::Unit, |_, x| vec![run(None, HeapOp::VecReverse, e, vec![lend(x[0])]), ret_unit()]),
            func(3, &[(list(e.clone()), R)], Ty::Unit, |_, _| vec![ret_unit()]),
        ];
        for (name, gone, mid) in mids {
            let build = |after: &dyn Fn(&mut FnBuilder, &Own, LocalId, Place) -> Block| {
                let mut fns = vec![owner_of((gone, false), |f, o| {
                    let mut code = vec![];
                    let i = f.temp(size());
                    code.push(bounds_check(i, copy(o.n[0]), pl(o.v)));
                    let part = cut(f, &mut code, pl(o.v), copy(o.n[0]), num(3));
                    // The spare element may be exchanged.
                    code.extend(mid(f, o));
                    code.extend(after(f, o, i, part));
                    code
                })];
                fns.extend(callees());
                fns
            };
            self.put(&format!("stale_{name}_write"), rows(), build(&|f, o, i, _| {
                let t = f.temp(Opt.ty());
                let p = pl_index(pl(o.v), i);
                vec![drop_(p.clone()), let_(t, Rvalue::None), assign(p, mov(t))]
            }));
            self.put(&format!("stale_{name}_read"), rows(), build(&|_, o, i, _| vec![variant_check(pl_index(pl(o.v), i), 1)]));
            self.put(&format!("stale_{name}_lent"), rows(), build(&|_, _, _, part| vec![go(None, 2, vec![Arg::Mut(part)])]));
        }
        // The length of a vector inside an element that another index may name.
        let deep = list(list(byte()));
        let bytes = |len: usize| Value::Vec((0..len).map(|k| u(k as i128)).collect(), len as u64);
        let rows = (0..2).flat_map(|i| (0..2).map(move |j| (i, j)));
        let rows: Vec<_> = rows.map(|(i, j)| vec![Value::Vec(vec![bytes(3), bytes(3)], 2), bytes(1), at(i), at(j)]).collect();
        for (k, name) in ["inner_kept", "inner_other", "inner_lent", "inner_looked", "inner_range"].into_iter().enumerate() {
            let mut fns = vec![func(
                0,
                &[(deep.clone(), V), (list(byte()), V), (size(), V), (size(), V)],
                byte(),
                |f, p| {
                    let v = f.local_mut("v", deep.clone());
                    let mut code = vec![let_(v, use_(mov(p[0])))];
                    let (a, b) = (spot(f, &mut code, pl(v), copy(p[2])), spot(f, &mut code, pl(v), copy(p[3])));
                    let inner = spot(f, &mut code, a, num(2));
                    match k {
                        1 => code.extend([drop_(b.clone()), assign(b, mov(p[1]))]),
                        2 => code.extend([go(None, 1, vec![Arg::Mut(b)]), drop_(pl(p[1]))]),
                        3 => code.extend([go(None, 2, vec![Arg::Shared(b)]), drop_(pl(p[1]))]),
                        4 => {
                            let part = cut(f, &mut code, pl(v), num(0), num(2));
                            code.extend([go(None, 3, vec![Arg::Mut(part)]), drop_(pl(p[1]))]);
                        }
                        _ => code.push(drop_(pl(p[1]))),
                    }
                    let t = f.temp(byte());
                    code.extend([let_(t, Rvalue::Load(inner)), drop_(pl(v)), ret(copy(t))]);
                    code
                },
            )];
            if k > 1 {
                fns.push(func(1, &[(list(byte()), W)], Ty::Unit, |_, x| {
                    vec![run(None, HeapOp::VecTruncate, &byte(), vec![lend(x[0]), val(num(0))]), ret_unit()]
                }));
                fns.push(func(2, &[(list(byte()), R)], Ty::Unit, |_, _| vec![ret_unit()]));
                fns.push(func(3, &[(slice(list(byte())), W)], Ty::Unit, |f, x| {
                    let mut code = vec![];
                    let first = spot(f, &mut code, pl(x[0]), num(0));
                    code.extend([run(None, HeapOp::VecTruncate, &byte(), vec![Arg::Mut(first), val(num(0))]), ret_unit()]);
                    code
                }));
            }
            self.put(name, rows.clone(), fns);
        }
    }
}

/// Programs whose first function borrows from outside.
fn borrowed(cases: &Vectors) {
    let e = Opt.ty();
    let cell = |n: i128| some(held(n));
    let opts = || vec![vec![cell(10), cell(20)], vec![none(), cell(20)], vec![cell(10), none()], vec![none(), none()]];
    let row = |n: i128, len: i128| Value::Array((0..len).map(|k| if k == 1 { none() } else { some(held(n + k)) }).collect());
    let unit = |params: &[(Ty, ParamMode)], k: fn(&mut FnBuilder, &mut Block, &[LocalId])| func(0, params, Ty::Unit, |f, p| {
        let mut code = vec![];
        k(f, &mut code, p);
        code.push(ret_unit());
        code
    });
    cases.put("outside_exchanged", opts(), vec![unit(&[(e.clone(), W), (e.clone(), W)], |_, code, p| {
        code.push(run(None, HeapOp::MemSwap, &Opt.ty(), vec![lend(p[0]), lend(p[1])]));
    })]);
    cases.put("outside_taken", opts(), vec![func(0, &[(e.clone(), W), (e.clone(), V)], e.clone(), |f, p| {
        let t = f.temp(Opt.ty());
        vec![run(Some(t), HeapOp::MemReplace, &Opt.ty(), vec![lend(p[0]), give(p[1])]), ret(mov(t))]
    })]);
    cases.put("outside_emptied", opts(), vec![unit(&[(e.clone(), W), (e.clone(), R)], |_, code, p| code.push(drop_(pl(p[0]))))]);
    cases.put("outside_moved", opts(), vec![func(0, &[(e.clone(), W), (e.clone(), R)], e.clone(), |_, p| vec![ret(mov(p[0]))])]);
    cases.put("outside_shared_dropped", opts(), vec![unit(&[(e.clone(), W), (e.clone(), R)], |_, code, p| code.push(drop_(pl(p[1]))))]);
    cases.put("outside_read", opts(), vec![func(0, &[(e.clone(), R), (e.clone(), R)], byte(), |f, p| {
        let t = f.temp(byte());
        vec![variant_check(pl(p[0]), 1), let_(t, Rvalue::Load(pl_deref(pl_payload(pl(p[0]), 1, 0)))), ret(copy(t))]
    })]);
    let rows = || (0..3).flat_map(|a| (0..4).map(move |b| (a, b))).map(|(a, b)| vec![row(10, 3), at(a), at(b)]).collect::<Vec<_>>();
    cases.put("outside_slice", rows(), vec![unit(&[(slice(e.clone()), W), (size(), V), (size(), V)], |f, code, p| {
        let part = cut(f, code, pl(p[0]), copy(p[1]), copy(p[2]));
        code.push(run(None, HeapOp::VecReverse, &Opt.ty(), vec![Arg::Mut(part)]));
        let q = spot(f, code, pl(p[0]), copy(p[1]));
        let t = f.temp(Opt.ty());
        code.extend([drop_(q.clone()), let_(t, Rvalue::None), assign(q, mov(t))]);
    })]);
    cases.put("outside_slice_emptied", rows(), vec![unit(&[(slice(e.clone()), W), (size(), V), (size(), V)], |f, code, p| {
        let q = spot(f, code, pl(p[0]), copy(p[1]));
        code.push(drop_(q));
    })]);
    let lists = || (0..4).map(|n| vec![stock(10, 3, 4), row(20, 2), at(n)]).collect::<Vec<_>>();
    cases.put("outside_vector", lists(), vec![unit(&[(list(e.clone()), W), (slice(e.clone()), R), (size(), V)], |f, code, p| {
        code.push(run(None, HeapOp::VecTruncate, &Opt.ty(), vec![lend(p[0]), same(p[2])]));
        let n = length(f, code, pl(p[1]));
        code.push(run(None, HeapOp::VecTruncate, &Opt.ty(), vec![lend(p[0]), same(n)]));
    })]);
    // Two equal ranges of one slice from outside, and a call below the entry.
    let twice = |hi: i128| vec![
        unit(&[(slice(e.clone()), W), (size(), V), (size(), V)], if hi == 0 {
            |f, code, p| {
                let (a, b) = (cut(f, code, pl(p[0]), num(0), copy(p[1])), cut(f, code, pl(p[0]), copy(p[2]), num(3)));
                code.push(go(None, 1, vec![Arg::Mut(a), Arg::Mut(b)]));
            }
        } else {
            |_, code, p| code.push(go(None, 1, vec![lend(p[0]), lend(p[0])]))
        }),
        func(1, &[(slice(e.clone()), W), (slice(e.clone()), W)], Ty::Unit, |_, x| {
            vec![run(None, HeapOp::VecReverse, &e, vec![lend(x[0])]), run(None, HeapOp::VecReverse, &e, vec![lend(x[1])]), ret_unit()]
        }),
    ];
    cases.put("outside_ranges", rows(), twice(0));
    cases.put("outside_twice", rows(), twice(1));
}

// Generated programs.

#[derive(Clone, Copy, PartialEq, Debug)]
enum Shape {
    One(K),
    List(K),
    Cut(K),
}
use Shape::*;

impl Shape {
    fn ty(self) -> Ty {
        match self {
            One(k) => k.ty(),
            List(k) => list(k.ty()),
            Cut(k) => slice(k.ty()),
        }
    }
    fn parts(self) -> Option<K> {
        match self {
            List(k) | Cut(k) => Some(k),
            One(_) => None,
        }
    }
}

#[derive(Clone)]
struct Spot {
    p: Place,
    s: Shape,
    writable: bool,
}

struct Lists<'d> {
    f: FnBuilder,
    dice: &'d mut Dice,
    slip: u64,
    sigs: &'d [Vec<(Shape, ParamMode)>],
    me: usize,
    spots: Vec<Spot>,
    sizes: Vec<LocalId>,
    flags: Vec<LocalId>,
    names: usize,
    loops: usize,
    /// Only operations with a contract.
    published: bool,
}

fn ranged(p: &Place) -> bool {
    matches!(p.proj.last(), Some(Proj::Range(..)))
}

impl Lists<'_> {
    fn slips(&mut self) -> bool {
        self.dice.chance(self.slip)
    }
    fn some(&mut self, good: impl Fn(&Spot) -> bool) -> Option<Spot> {
        let all: Vec<&Spot> = self.spots.iter().filter(|s| good(s)).collect();
        let n = all.len();
        (n > 0).then(|| all[n - 1 - self.dice.below(n).min(self.dice.below(n))].clone())
    }
    fn number(&mut self) -> Operand {
        if self.sizes.is_empty() || self.dice.chance(55) { num((self.dice.below(6) / 2) as i128) } else { copy(self.dice.one(&self.sizes)) }
    }
    fn add(&mut self, p: Place, s: Shape, writable: bool) {
        self.spots.push(Spot { p, s, writable });
    }
    /// The elements of `p` have no known places any more.
    fn forget(&mut self, p: &Place) {
        if !self.slips() {
            self.spots.retain(|x| x.p.local != p.local || x.p.proj.len() <= p.proj.len());
        }
    }
    fn index(&mut self, code: &mut Block) {
        let Some(c) = self.some(|s| s.s.parts().is_some() && !ranged(&s.p)) else { return };
        let i = self.number();
        let p = spot(&mut self.f, code, c.p, i);
        self.add(p, One(c.s.parts().unwrap()), c.writable);
    }
    fn range(&mut self, code: &mut Block) {
        let Some(c) = self.some(|s| s.s.parts().is_some() && !ranged(&s.p)) else { return };
        let hi = if self.dice.chance(60) { copy(length(&mut self.f, code, c.p.clone())) } else { self.number() };
        let lo = num(self.dice.below(2) as i128);
        let p = cut(&mut self.f, code, c.p, lo, hi);
        self.add(p, Cut(c.s.parts().unwrap()), c.writable);
    }
    /// Replaces, reads or drops an element.
    fn touch(&mut self, code: &mut Block) {
        let Some(c) = self.some(|s| matches!(s.s, One(_))) else { return };
        let One(k) = c.s else { return };
        let write = c.writable || self.slips();
        match k {
            Byte if write => code.push(assign(c.p, int(self.dice.below(9) as i128))),
            Cell if write => code.push(assign(pl_deref(c.p), int(self.dice.below(9) as i128))),
            Byte | Cell => {
                let t = self.f.temp(byte());
                code.push(let_(t, Rvalue::Load(if k == Cell { pl_deref(c.p) } else { c.p })));
            }
            _ if write => {
                code.push(drop_(c.p.clone()));
                if !self.slips() {
                    let t = self.f.temp(k.ty());
                    code.extend([let_(t, Rvalue::None), assign(c.p, mov(t))]);
                }
            }
            _ => {
                let t = self.f.temp(Ty::Int(IntTy::U32));
                code.push(let_(t, Rvalue::Tag(c.p)));
            }
        }
    }
    /// A value for a vector, if one can be made here.
    fn fresh(&mut self, k: K, code: &mut Block) -> Option<LocalId> {
        let t = self.f.temp(k.ty());
        code.push(let_(t, match k {
            Byte => use_(int(self.dice.below(9) as i128)),
            Opt => Rvalue::None,
            _ => return None,
        }));
        Some(t)
    }
    fn gone(&mut self, k: K, t: LocalId, code: &mut Block) {
        if !k.plain() && !self.slips() {
            code.push(drop_(pl(t)));
        }
    }
    fn operate(&mut self, code: &mut Block) {
        let slip = self.slips();
        let Some(c) = self.some(|s| matches!(s.s, List(_)) && (s.writable || slip)) else { return };
        let List(k) = c.s else { return };
        let (t, v) = (k.ty(), Arg::Mut(c.p.clone()));
        let blind = self.slips();
        let what = self.dice.below(10);
        if self.published && matches!(what, 3 | 6 | 8) {
            return;
        }
        match what {
            0..=2 => {
                let mut made = vec![];
                let Some(x) = self.fresh(k, &mut made) else { return };
                code.extend(made);
                let i = self.number();
                let insert = self.dice.chance(35) && !self.published;
                let mut args = vec![v];
                if insert {
                    args.push(val(i.clone()));
                }
                args.push(val(if k.plain() { copy(x) } else { mov(x) }));
                let act = run(None, if insert { HeapOp::VecInsert } else { HeapOp::VecPush }, &t, args);
                if blind {
                    code.push(act);
                } else {
                    let ok = room(&mut self.f, code, &t, &c.p, num(1));
                    let mut both = ok;
                    if insert {
                        let n = length(&mut self.f, code, c.p.clone());
                        let low = self.f.temp(Ty::Bool);
                        both = self.f.temp(Ty::Bool);
                        code.push(let_(low, bin(BinOp::Le, i, copy(n))));
                        code.push(if_(copy(low), vec![let_(both, use_(copy(ok)))], vec![let_(both, use_(cbool(false)))]));
                    }
                    let mut other = vec![];
                    self.gone(k, x, &mut other);
                    code.push(if_(copy(both), vec![act], other));
                }
            }
            3 => {
                let r = self.f.temp(maybe(t.clone()));
                code.push(run(Some(r), HeapOp::VecPop, &t, vec![v]));
                self.gone(k, r, code);
            }
            4..=5 => {
                // The index may belong to another vector, or to an earlier length.
                let i = if blind { self.number() } else {
                    let j = self.number();
                    let i = self.f.temp(size());
                    code.push(bounds_check(i, j, c.p.clone()));
                    copy(i)
                };
                let r = self.f.temp(t.clone());
                let op = if self.published { HeapOp::VecRemove } else { self.dice.one(&[HeapOp::VecRemove, HeapOp::VecSwapRemove]) };
                code.push(run(Some(r), op, &t, vec![v, val(i)]));
                self.gone(k, r, code);
            }
            6 => {
                let n = self.number();
                code.push(run(None, HeapOp::VecTruncate, &t, vec![v, val(n)]));
            }
            7 => {
                // The vector becomes an empty one.
                let r = self.f.temp(list(t.clone()));
                code.push(run(Some(r), HeapOp::VecNew, &t, vec![]));
                if self.dice.chance(50) {
                    let old = self.f.temp(list(t.clone()));
                    code.push(run(Some(old), HeapOp::MemReplace, &list(t), vec![v, val(mov(r))]));
                    code.push(drop_(pl(old)));
                } else {
                    if !blind {
                        code.push(drop_(c.p.clone()));
                    }
                    code.push(assign(c.p.clone(), mov(r)));
                }
            }
            8 => {
                let Some(d) = self.some(|s| s.s == c.s && s.writable && (s.p != c.p || slip)) else { return };
                code.push(run(None, HeapOp::MemSwap, &list(t), vec![v, Arg::Mut(d.p.clone())]));
                self.forget(&d.p);
            }
            _ => {
                if k != Byte {
                    return;
                }
                let Some(d) = self.some(|s| s.s.parts() == Some(Byte) && (s.p.local != c.p.local || slip)) else { return };
                let n = length(&mut self.f, code, d.p.clone());
                let act = run(None, HeapOp::VecExtendFromSlice, &t, vec![v, Arg::Shared(d.p)]);
                if blind {
                    code.push(act);
                } else {
                    let ok = room(&mut self.f, code, &t, &c.p, copy(n));
                    code.push(if_(copy(ok), vec![act], vec![]));
                }
            }
        }
        self.forget(&c.p);
    }
    /// An operation on elements, which keeps the length.
    fn arrange(&mut self, code: &mut Block) {
        let slip = self.slips();
        let Some(c) = self.some(|s| s.s.parts().is_some() && (s.writable || slip)) else { return };
        let t = c.s.parts().unwrap().ty();
        if !self.published && self.dice.chance(50) {
            code.push(run(None, HeapOp::VecReverse, &t, vec![Arg::Mut(c.p)]));
            return;
        }
        let mut ends = vec![Arg::Mut(c.p.clone())];
        for _ in 0..2 {
            let i = self.number();
            ends.push(val(if self.slips() || ranged(&c.p) { i } else {
                let j = self.f.temp(size());
                code.push(bounds_check(j, i, c.p.clone()));
                copy(j)
            }));
        }
        code.push(run(None, HeapOp::SliceSwap, &t, ends));
    }
    fn call(&mut self, code: &mut Block) {
        let last = self.sigs.len() - 1;
        if self.me == last {
            return;
        }
        let k = self.me + 1 + self.dice.below(last - self.me);
        let mut args = vec![];
        let mut used: Vec<(Place, bool)> = vec![];
        for (s, mode) in &self.sigs[k] {
            let (s, own) = (*s, *mode == W);
            if *mode == V {
                let l = if s == One(Size) {
                    if self.sizes.is_empty() {
                        return;
                    }
                    self.dice.one(&self.sizes)
                } else {
                    self.dice.one(&self.flags)
                };
                args.push(same(l));
                continue;
            }
            let (slip, seen) = (self.slips(), used.clone());
            let clear = |p: &Place| slip || seen.iter().all(|(q, o)| !(*o || own) || p.local != q.local || p.proj.len().min(q.proj.len()) > 0 && p != q);
            let found = self.some(|x| (match s {
                Cut(k) => x.s.parts() == Some(k),
                _ => x.s == s,
            }) && (x.writable || !own || slip) && clear(&x.p));
            let Some(x) = found else { return };
            used.push((x.p.clone(), own));
            args.push(if own { Arg::Mut(x.p) } else { Arg::Shared(x.p) });
        }
        code.push(go(None, k as u32, args));
        let lists: Vec<bool> = self.sigs[k].iter().filter(|(_, m)| *m != V).map(|(s, _)| matches!(s, List(_))).collect();
        for ((p, own), whole) in used.into_iter().zip(lists) {
            if own && whole {
                self.forget(&p);
            }
        }
    }
    fn inner(&mut self, depth: usize) -> Block {
        let (n, m) = (self.spots.clone(), self.sizes.len());
        let code = self.block(depth, 3);
        if !self.slips() {
            // Lengths that the block may have changed.
            let after = std::mem::replace(&mut self.spots, n);
            self.spots.retain(|x| x.p.proj.is_empty() || after.iter().any(|y| y.p == x.p));
            self.sizes.truncate(m);
        }
        code
    }
    fn block(&mut self, depth: usize, most: usize) -> Block {
        let mut code = vec![];
        for _ in 0..1 + self.dice.below(most) {
            match self.dice.below(20) {
                0..=3 => self.index(&mut code),
                4..=5 => self.range(&mut code),
                6..=8 => self.touch(&mut code),
                9..=13 => self.operate(&mut code),
                14 => self.arrange(&mut code),
                15..=17 => self.call(&mut code),
                18 if depth > 0 => {
                    let yes = self.inner(depth - 1);
                    let no = if self.dice.chance(50) { self.inner(depth - 1) } else { vec![] };
                    let c = self.dice.one(&self.flags);
                    code.push(if_(copy(c), yes, no));
                }
                19 if depth > 0 && self.loops == 0 => self.each(&mut code, depth - 1),
                _ => self.index(&mut code),
            }
        }
        code
    }
    /// A loop over the indices of a container, whose length is read again.
    fn each(&mut self, code: &mut Block, depth: usize) {
        let Some(c) = self.some(|s| s.s.parts().is_some() && !ranged(&s.p)) else { return };
        self.loops += 1;
        self.names += 1;
        let i = self.f.local_mut(&format!("i{}", self.names), size());
        let (n, on, j) = (self.f.temp(size()), self.f.temp(Ty::Bool), self.f.temp(size()));
        let sizes = self.sizes.len();
        if !self.slips() {
            self.spots.retain(|x| x.p.proj.is_empty() || x.p == c.p);
        }
        let mut body = vec![];
        let e = spot(&mut self.f, &mut body, c.p.clone(), copy(i));
        self.add(e, One(c.s.parts().unwrap()), c.writable);
        body.extend(self.block(depth, 4));
        body.extend([let_(j, bin(BinOp::Add, copy(i), num(1))), assign(pl(i), copy(j))]);
        self.spots.retain(|x| x.p.proj.is_empty());
        self.sizes.truncate(sizes);
        let head = vec![let_(n, Rvalue::Len(c.p)), let_(on, bin(BinOp::Lt, copy(i), copy(n)))];
        code.extend([let_(i, use_(num(0))), while_(head, copy(on), vec![], vec![], body)]);
        self.loops -= 1;
    }
}

fn piece(dice: &mut Dice, sigs: &[Vec<(Shape, ParamMode)>], me: usize, slip: u64, published: bool) -> Func {
    let gives = me == 0 && sigs[0][0].1 == V;
    let ret_ty = if gives { sigs[0][0].0.ty() } else { Ty::Unit };
    let mut f = FnBuilder::new(M, &format!("f{me}"), ret_ty);
    f.without_termination().public();
    let ids: Vec<LocalId> = sigs[me].iter().enumerate().map(|(i, (s, m))| f.param(&format!("p{i}"), s.ty(), *m)).collect();
    let mut g = Lists { f, dice, slip, sigs, me, spots: vec![], sizes: vec![], flags: vec![], names: 0, loops: 0, published };
    let mut code = vec![];
    let mut own = vec![];
    for (id, (s, m)) in ids.iter().zip(&sigs[me]) {
        match (s, *m) {
            (One(Size), _) => g.sizes.push(*id),
            (One(Flag), _) => g.flags.push(*id),
            (_, V) => {
                let x = g.f.local_mut(&format!("x{}", own.len()), s.ty());
                code.push(let_(x, use_(mov(*id))));
                g.add(pl(x), *s, true);
                own.push(x);
            }
            _ => g.add(pl(*id), *s, *m == W),
        }
    }
    code.extend(g.block(2, if me == 0 { 9 } else { 5 }));
    for x in &own[usize::from(gives)..] {
        if !g.slips() {
            code.push(drop_(pl(*x)));
        }
    }
    code.push(if gives { ret(mov(own[0])) } else { ret_unit() });
    g.f.finish(code)
}

/// The first function owns two vectors, or borrows from outside. The others
/// borrow.
fn assembly(dice: &mut Dice, slip: u64, outside: bool, published: bool) -> Group {
    let first = dice.one(&ELEMENTS);
    let kinds = [first, if dice.chance(60) { first } else { dice.one(&ELEMENTS) }];
    let mut first = |k| match dice.below(8) {
        _ if !outside => (List(k), V),
        0 => (List(k), V),
        1..=3 => (List(k), dice.one(&[R, W, W])),
        4..=6 => (Cut(k), dice.one(&[R, W, W])),
        _ => (One(k), dice.one(&[R, W, W])),
    };
    let mut sigs = vec![kinds.map(&mut first).to_vec()];
    sigs[0].extend([(One(Size), V); 3]);
    sigs[0].extend([(One(Flag), V); 2]);
    for _ in 0..1 + dice.below(3) {
        let mut sig = vec![];
        for _ in 0..1 + dice.below(3) {
            let k = dice.one(&kinds);
            let s = match dice.below(8) {
                0..=3 => List(k),
                4..=6 => Cut(k),
                _ => One(k),
            };
            sig.push((s, dice.one(&[R, W, W])));
        }
        sig.extend([(One(Size), V), (One(Flag), V)]);
        sigs.push(sig);
    }
    let fns = (0..sigs.len()).map(|k| piece(dice, &sigs, k, slip, published)).collect();
    let rows = (0..8)
        .map(|r| {
            let mut row: Vec<Value> = (0..2)
                .map(|k| {
                    let n = dice.below(5);
                    let spare = dice.below(3);
                    let part = |i: usize| kinds[k].value(r + i, (10 + 40 * k as i128) + 4 * i as i128);
                    match sigs[0][k].0 {
                        List(_) => Value::Vec((0..n).map(part).collect(), (n + spare) as u64),
                        Cut(_) => Value::Array((0..n).map(part).collect()),
                        One(_) => part(0),
                    }
                })
                .collect();
            row.extend((0..3).map(|_| at(dice.below(5) as i128)));
            row.extend([0, 1].map(|_| Value::Bool(dice.chance(50))));
            row
        })
        .collect();
    Group { fns, depth: 5, rows }
}

fn main() {
    let args: Vec<_> = env::args_os().skip(1).collect();
    let folder = Path::new(&args[0]);
    assert_eq!(args[1].to_str(), Some("vectors"), "the only family is vectors");
    // The last argument is the number of generated batches.
    let count = args[2].to_str().unwrap().parse().unwrap();
    OPERATIONS.set(kit()).unwrap();
    let cases = Vectors { folder };
    cases.operations();
    cases.stale();
    borrowed(&cases);
    let mut dice = Dice(20_261_225);
    for k in 0..count {
        let outside = k % 2 == 1;
        let mut batch = Batch::new(folder, &format!("{}_{k:03}", if outside { "borrowed" } else { "vectors" }), types);
        for _ in 0..3 {
            let small = |g: &Group| g.fns.iter().all(|f| f.locals.len() <= 200);
            let (slip, published) = ([0, 3, 6, 10][k / 2 % 4], k / 8 % 2 == 0);
            batch.add(std::iter::repeat_with(|| assembly(&mut dice, slip, outside, published)).find(small).unwrap());
        }
        batch.write();
    }
}
