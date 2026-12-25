//! Slices through the real validator and interpreter: arrays lent whole or as
//! ranges, and functions that check, read, write and lend parts of a slice.
//! The record format is that of `data_call.rs`.

use makoto_core::*;
use makoto_interp::Value;
use makoto_validate::build::*;
use std::{env, path::Path};

#[allow(dead_code)]
#[path = "data_call.rs"]
mod calls;
use calls::*;

fn slice(k: K) -> Ty {
    Ty::Slice(Box::new(k.ty()))
}
fn array(k: K, n: u32) -> Ty {
    Ty::Array(Box::new(k.ty()), n)
}
fn size() -> Ty {
    Size.ty()
}
fn num(n: i128) -> Operand {
    cint(n, IntTy::Usize)
}
fn range(p: Place, lo: LocalId, hi: LocalId) -> Place {
    pl_range(p, lo, hi)
}
fn payload(p: Place) -> Place {
    pl_deref(pl_payload(p, 1, 0))
}
fn field(mut p: Place, k: u32) -> Place {
    p.proj.push(Proj::Field(k));
    p
}

// Directed programs.

/// An array of three optional boxes in a mutable local, and four sizes.
struct Three {
    x: LocalId,
    n: Vec<LocalId>,
}

fn boxes() -> Value {
    Value::Array((0..3).map(|k| some(held(10 + k))).collect())
}
fn rows(sizes: &[[i128; 4]]) -> Vec<Vec<Value>> {
    sizes.iter().map(|r| std::iter::once(boxes()).chain(r.iter().map(|n| at(*n))).collect()).collect()
}
/// Every pair of bounds up to four, and then the same pair again.
fn bounds() -> Vec<Vec<Value>> {
    let all: Vec<_> = (0..5).flat_map(|a| (0..5).map(move |b| [a, b, a, b])).collect();
    rows(&all)
}
/// Two ranges in an array of three.
fn quads() -> Vec<Vec<Value>> {
    let cuts = |f: fn(i128, i128) -> bool| (0..4).flat_map(move |a| (0..4).map(move |b| (a, b))).filter(move |(a, b)| f(*a, *b));
    let all: Vec<_> = cuts(|a, b| a <= b).flat_map(|(a, b)| cuts(|c, d| c <= d).map(move |(c, d)| [a, b, c, d])).collect();
    rows(&all)
}
fn with(mid: impl FnOnce(&mut FnBuilder, &Three) -> Block) -> Func {
    let t = array(Opt, 3);
    func(0, &[(t.clone(), V), (size(), V), (size(), V), (size(), V), (size(), V)], t.clone(), |f, p| {
        let x = f.local_mut("x", t);
        let mut code = vec![let_(x, use_(mov(p[0])))];
        code.extend(mid(f, &Three { x, n: p[1..].to_vec() }));
        code.push(ret(mov(x)));
        code
    })
}
/// A checked range of `p` between two sizes.
fn cut(f: &mut FnBuilder, code: &mut Block, p: Place, lo: Operand, hi: Operand) -> Place {
    let (a, b) = (f.temp(size()), f.temp(size()));
    code.push(range_check(p.clone(), lo, hi, a, b));
    range(p, a, b)
}
fn spot(f: &mut FnBuilder, code: &mut Block, p: Place, i: Operand) -> Place {
    let t = f.temp(size());
    code.push(bounds_check(t, i, p.clone()));
    pl_index(p, t)
}
fn wipe(f: &mut FnBuilder, code: &mut Block, p: Place) {
    let t = f.temp(Opt.ty());
    code.extend([drop_(p.clone()), let_(t, Rvalue::None), assign(p, mov(t))]);
}
/// A function over one slice of optional boxes.
fn over(k: usize, mode: ParamMode, body: impl FnOnce(&mut FnBuilder, &mut Block, LocalId)) -> Func {
    func(k, &[(slice(Opt), mode)], Ty::Unit, |f, x| {
        let mut code = vec![];
        body(f, &mut code, x[0]);
        code.push(ret_unit());
        code
    })
}
/// Empties the first element of its slice.
fn first(k: usize) -> Func {
    over(k, W, |f, code, s| {
        let p = spot(f, code, pl(s), num(0));
        wipe(f, code, p);
    })
}
/// The ranges between the first two and the last two sizes.
fn cuts(f: &mut FnBuilder, code: &mut Block, t: &Three) -> (Place, Place) {
    let a = cut(f, code, pl(t.x), copy(t.n[0]), copy(t.n[1]));
    (a, cut(f, code, pl(t.x), copy(t.n[2]), copy(t.n[3])))
}
fn idle(k: usize, params: &[(Ty, ParamMode)]) -> Func {
    func(k, params, Ty::Unit, |_, _| vec![ret_unit()])
}

fn slices(cases: &Cases) {
    let once = || rows(&[[0, 1, 2, 3]]);
    let part = || slice(Opt);
    cases.put("slice_whole", 3, once(), vec![with(|_, t| vec![go(None, 1, vec![lend(t.x)])]), first(1)]);
    cases.put("slice_range", 3, bounds(), vec![
        with(|f, t| {
            let mut code = vec![];
            let p = cut(f, &mut code, pl(t.x), copy(t.n[0]), copy(t.n[1]));
            code.push(go(None, 1, vec![Arg::Mut(p)]));
            code
        }),
        first(1),
    ]);
    // Range ends without a check, in the other order, of two checks, of
    // another array.
    let ends = |pick: fn([LocalId; 4], &Three) -> (LocalId, LocalId)| with(move |f, t| {
        let ends: [LocalId; 4] = std::array::from_fn(|_| f.temp(size()));
        let (lo, hi) = pick(ends, t);
        vec![
            range_check(pl(t.x), copy(t.n[0]), copy(t.n[1]), ends[0], ends[1]),
            range_check(pl(t.x), copy(t.n[2]), copy(t.n[3]), ends[2], ends[3]),
            go(None, 1, vec![Arg::Mut(range(pl(t.x), lo, hi))]),
        ]
    });
    cases.put("range_unchecked", 3, bounds(), vec![
        with(|_, t| vec![go(None, 1, vec![Arg::Mut(range(pl(t.x), t.n[0], t.n[1]))])]),
        idle(1, &[(part(), W)]),
    ]);
    cases.put("range_reversed", 3, bounds(), vec![ends(|e, _| (e[1], e[0])), idle(1, &[(part(), W)])]);
    cases.put("range_mixed", 3, quads(), vec![ends(|e, _| (e[0], e[3])), idle(1, &[(part(), W)])]);
    cases.put("range_half", 3, quads(), vec![ends(|e, t| (e[0], t.n[2])), idle(1, &[(part(), W)])]);
    // Two slices of different lengths. An index and a range belong to one.
    let halves = |k: fn(&mut FnBuilder, &mut Block, &[LocalId])| vec![
        with(|f, t| {
            let mut code = vec![];
            let a = cut(f, &mut code, pl(t.x), num(0), num(2));
            let b = cut(f, &mut code, pl(t.x), num(2), num(3));
            code.push(go(None, 1, vec![Arg::Mut(a), Arg::Mut(b), same(t.n[0])]));
            code
        }),
        func(1, &[(part(), W), (part(), W), (size(), V)], Ty::Unit, |f, x| {
            let mut code = vec![];
            k(f, &mut code, x);
            code.push(ret_unit());
            code
        }),
        first(2),
    ];
    let two = || rows(&[[0, 0, 0, 0], [1, 0, 0, 0], [2, 0, 0, 0]]);
    cases.put("index_own", 3, two(), halves(|f, code, x| {
        let p = spot(f, code, pl(x[1]), copy(x[2]));
        wipe(f, code, p);
    }));
    cases.put("index_other", 3, two(), halves(|f, code, x| {
        let t = f.temp(size());
        code.push(bounds_check(t, copy(x[2]), pl(x[0])));
        wipe(f, code, pl_index(pl(x[1]), t));
    }));
    cases.put("range_other", 3, two(), halves(|f, code, x| {
        let (a, b) = (f.temp(size()), f.temp(size()));
        code.push(range_check(pl(x[0]), copy(x[2]), num(2), a, b));
        code.push(go(None, 2, vec![Arg::Mut(range(pl(x[1]), a, b))]));
    }));
    cases.put("range_deeper", 3, two(), halves(|f, code, x| {
        let p = cut(f, code, pl(x[0]), copy(x[2]), num(2));
        code.push(go(None, 2, vec![Arg::Mut(p)]));
    }));

    // What a loan of a slice leaves. The length stays, so an index and a range
    // stay checked. The variant of an element does not.
    let after = |lent: fn(LocalId, &Place) -> Place, last: fn(&mut FnBuilder, &mut Block, LocalId, Place)| vec![
        with(|_, t| vec![go(None, 1, vec![lend(t.x)])]),
        over(1, W, move |f, code, s| {
            let p = spot(f, code, pl(s), num(0));
            code.push(variant_check(p.clone(), 1));
            code.push(go(None, 2, vec![Arg::Mut(lent(s, &p))]));
            last(f, code, s, p);
        }),
        first(2),
    ];
    let read = |f: &mut FnBuilder, code: &mut Block, _: LocalId, p: Place| {
        let t = f.temp(byte());
        code.push(let_(t, Rvalue::Load(payload(p))));
    };
    cases.put("slice_index_kept", 4, once(), after(|s, _| pl(s), |f, code, _, p| wipe(f, code, p)));
    cases.put("slice_check_ended", 4, once(), after(|s, _| pl(s), read));
    cases.put("slice_check_again", 4, once(), after(|s, _| pl(s), |f, code, _, p| {
        code.push(variant_check(p.clone(), 1));
        let t = f.temp(byte());
        code.push(let_(t, Rvalue::Load(payload(p))));
    }));
    cases.put("range_kept", 4, once(), vec![
        with(|f, t| {
            let mut code = vec![];
            let p = cut(f, &mut code, pl(t.x), num(1), num(3));
            let args = |p: &Place| vec![Arg::Mut(p.clone())];
            code.extend([go(None, 1, args(&p)), go(None, 1, vec![lend(t.x)]), go(None, 1, args(&p))]);
            code
        }),
        first(1),
    ]);
    // A range that may hold the checked element.
    cases.put("range_check_ended", 3, bounds(), vec![
        with(|f, t| {
            let mut code = vec![];
            let e = spot(f, &mut code, pl(t.x), num(1));
            code.push(variant_check(e.clone(), 1));
            let p = cut(f, &mut code, pl(t.x), copy(t.n[0]), copy(t.n[1]));
            code.push(go(None, 1, vec![Arg::Mut(p)]));
            let out = f.temp(byte());
            code.push(let_(out, Rvalue::Load(payload(e))));
            code
        }),
        first(1),
    ]);

    // Elements that are missing.
    let gone = |tail: fn(&mut FnBuilder, &mut Block, LocalId, Place)| vec![
        with(|_, t| vec![go(None, 1, vec![lend(t.x)])]),
        over(1, W, move |f, code, s| {
            let p = spot(f, code, pl(s), num(0));
            code.push(drop_(p.clone()));
            tail(f, code, s, p);
        }),
        idle(2, &[(part(), R)]),
    ];
    cases.put("slice_emptied", 4, once(), gone(|_, _, _, _| {}));
    cases.put("slice_emptied_lent", 4, once(), gone(|_, code, s, _| code.push(go(None, 2, vec![look(s)]))));
    cases.put("range_emptied_lent", 4, bounds(), vec![
        with(|f, t| {
            let mut code = vec![];
            let e = spot(f, &mut code, pl(t.x), num(1));
            let p = cut(f, &mut code, pl(t.x), copy(t.n[0]), copy(t.n[1]));
            code.push(drop_(e.clone()));
            code.push(go(None, 1, vec![Arg::Shared(p)]));
            let v = f.temp(Opt.ty());
            code.extend([let_(v, Rvalue::None), assign(e, mov(v))]);
            code
        }),
        idle(1, &[(part(), R)]),
    ]);
    // A slice has no value of its own.
    let body = |mode, k: fn(&mut FnBuilder, &mut Block, LocalId)| vec![
        with(move |_, t| vec![go(None, 1, vec![if mode == W { lend(t.x) } else { look(t.x) }])]),
        over(1, mode, k),
        first(2),
    ];
    cases.put("slice_assigned", 4, once(), body(W, |f, code, s| {
        let (a, b) = (f.temp(Opt.ty()), f.temp(array(Opt, 1)));
        code.extend([let_(a, Rvalue::None), let_(b, Rvalue::Array(vec![mov(a)])), drop_(pl(s)), assign(pl(s), mov(b))]);
    }));
    cases.put("slice_dropped", 4, once(), body(W, |_, code, s| code.push(drop_(pl(s)))));
    cases.put("range_dropped", 4, once(), body(W, |f, code, s| {
        let p = cut(f, code, pl(s), num(0), num(1));
        code.push(drop_(p));
    }));
    cases.put("shared_written", 4, once(), body(R, |f, code, s| {
        let p = spot(f, code, pl(s), num(0));
        wipe(f, code, p);
    }));
    cases.put("shared_lent", 4, once(), body(R, |_, code, s| code.push(go(None, 2, vec![lend(s)]))));
    cases.put("slice_measured", 4, once(), body(R, |f, code, s| {
        let n = f.temp(size());
        code.push(let_(n, Rvalue::Len(pl(s))));
        let p = cut(f, code, pl(s), num(1), copy(n));
        let m = f.temp(size());
        code.push(let_(m, Rvalue::Len(p.clone())));
        // Checks of a range, whose names no place can use.
        let (i, a, b) = (f.temp(size()), f.temp(size()), f.temp(size()));
        code.extend([bounds_check(i, num(1), p.clone()), range_check(p, num(2), copy(m), a, b)]);
    }));

    // Two loans of one array.
    let pair = |build: fn(&mut FnBuilder, &mut Block, &Three) -> Vec<Arg>, params: Vec<(Ty, ParamMode)>| vec![
        with(move |f, t| {
            let mut code = vec![];
            let args = build(f, &mut code, t);
            code.push(go(None, 1, args));
            code
        }),
        idle(1, &params),
    ];
    cases.put("ranges_two", 3, quads(), pair(|f, code, t| {
        let (a, b) = cuts(f, code, t);
        vec![Arg::Mut(a), Arg::Mut(b)]
    }, vec![(part(), W), (part(), W)]));
    cases.put("ranges_read", 3, quads(), pair(|f, code, t| {
        let (a, b) = cuts(f, code, t);
        vec![Arg::Shared(a), Arg::Mut(b)]
    }, vec![(part(), R), (part(), W)]));
    cases.put("ranges_both_read", 3, quads(), pair(|f, code, t| {
        let (a, b) = cuts(f, code, t);
        vec![Arg::Shared(a), Arg::Shared(b)]
    }, vec![(part(), R), (part(), R)]));
    cases.put("range_and_index", 3, quads(), pair(|f, code, t| {
        let a = cut(f, code, pl(t.x), copy(t.n[0]), copy(t.n[1]));
        vec![Arg::Mut(a), Arg::Mut(spot(f, code, pl(t.x), copy(t.n[2])))]
    }, vec![(part(), W), (Opt.ty(), W)]));
    cases.put("index_and_range", 3, quads(), pair(|f, code, t| {
        let e = spot(f, code, pl(t.x), copy(t.n[2]));
        code.push(variant_check(e.clone(), 1));
        let a = cut(f, code, pl(t.x), copy(t.n[0]), copy(t.n[1]));
        vec![Arg::Mut(payload(e)), Arg::Shared(a)]
    }, vec![(byte(), W), (part(), R)]));
    cases.put("range_twice", 3, bounds(), pair(|f, code, t| {
        let a = cut(f, code, pl(t.x), copy(t.n[0]), copy(t.n[1]));
        vec![Arg::Mut(a.clone()), Arg::Mut(a)]
    }, vec![(part(), W), (part(), W)]));
    cases.put("range_and_whole", 3, bounds(), pair(|f, code, t| {
        let a = cut(f, code, pl(t.x), copy(t.n[0]), copy(t.n[1]));
        vec![Arg::Mut(a), look(t.x)]
    }, vec![(part(), W), (part(), R)]));
    cases.put("range_and_moved", 3, bounds(), pair(|f, code, t| {
        let a = cut(f, code, pl(t.x), copy(t.n[0]), copy(t.n[1]));
        vec![Arg::Shared(a), give(t.x)]
    }, vec![(part(), R), (array(Opt, 3), V)]));
    // Four loans leave six claims.
    cases.put("four_loans", 3, quads(), pair(|f, code, t| {
        let (a, b) = cuts(f, code, t);
        let (i, j) = (spot(f, code, pl(t.x), copy(t.n[1])), spot(f, code, pl(t.x), copy(t.n[2])));
        vec![Arg::Mut(a), Arg::Mut(i), Arg::Mut(b), Arg::Mut(j)]
    }, vec![(part(), W), (Opt.ty(), W), (part(), W), (Opt.ty(), W)]));

    // A slice whose halves are lent until one element is left.
    cases.put("slice_deep", 7, bounds(), vec![
        with(|f, t| {
            let mut code = vec![];
            let p = cut(f, &mut code, pl(t.x), copy(t.n[0]), copy(t.n[1]));
            code.push(go(None, 1, vec![Arg::Mut(p)]));
            code
        }),
        over(1, W, |f, code, s| {
            let (n, m, on, one) = (f.temp(size()), f.temp(size()), f.temp(Ty::Bool), f.temp(Ty::Bool));
            code.push(let_(n, Rvalue::Len(pl(s))));
            code.push(let_(on, bin(BinOp::Gt, copy(n), num(1))));
            let mut more = vec![let_(m, bin(BinOp::Div, copy(n), num(2)))];
            let a = cut(f, &mut more, pl(s), num(0), copy(m));
            let b = cut(f, &mut more, pl(s), copy(m), copy(n));
            more.extend([go(None, 1, vec![Arg::Mut(a)]), go(None, 1, vec![Arg::Mut(b)])]);
            code.push(let_(one, bin(BinOp::Eq, copy(n), num(1))));
            let mut last = vec![];
            let p = spot(f, &mut last, pl(s), num(0));
            wipe(f, &mut last, p);
            code.push(if_(copy(on), more, vec![if_(copy(one), last, vec![])]));
        }),
    ]);

    // Ranges below an index, a field and a box.
    let grid = || {
        let row = |n| Value::Array(vec![some(held(n)), some(held(n + 1))]);
        let all = (0..3).flat_map(|i| (0..3).map(move |j| (i, j)));
        all.map(|(i, j)| vec![Value::Array(vec![row(10), row(20)]), at(i), at(j)]).collect::<Vec<_>>()
    };
    let grids = |build: fn(&mut FnBuilder, &mut Block, LocalId, &[LocalId]) -> Vec<Arg>, params: Vec<(Ty, ParamMode)>| {
        let t = array(Cells, 2);
        vec![
            func(0, &[(t.clone(), V), (size(), V), (size(), V)], t.clone(), |f, p| {
                let x = f.local_mut("x", t);
                let mut code = vec![let_(x, use_(mov(p[0])))];
                let args = build(f, &mut code, x, &p[1..]);
                code.extend([go(None, 1, args), ret(mov(x))]);
                code
            }),
            idle(1, &params),
        ]
    };
    cases.put("range_below", 3, grid(), grids(|f, code, x, n| {
        let (a, b) = (spot(f, code, pl(x), copy(n[0])), spot(f, code, pl(x), copy(n[1])));
        let r = cut(f, code, a, num(0), num(1));
        vec![Arg::Mut(r), Arg::Mut(cut(f, code, b, num(1), num(2)))]
    }, vec![(part(), W), (part(), W)]));
    cases.put("range_beside", 3, grid(), grids(|f, code, x, n| {
        let a = spot(f, code, pl(x), num(0));
        let r = cut(f, code, a.clone(), num(0), num(1));
        let e = spot(f, code, a, copy(n[0]));
        vec![Arg::Mut(r), Arg::Mut(e)]
    }, vec![(part(), W), (Opt.ty(), W)]));
    cases.put("range_of_rows", 3, grid(), grids(|f, code, x, n| {
        let r = cut(f, code, pl(x), num(0), copy(n[0]));
        let e = spot(f, code, pl(x), copy(n[1]));
        vec![Arg::Mut(r), Arg::Mut(e)]
    }, vec![(slice(Cells), W), (part(), W)]));
    // Nothing follows a range.
    cases.put("range_not_last", 3, grid(), grids(|f, code, x, _| {
        let r = cut(f, code, pl(x), num(0), num(2));
        vec![Arg::Shared(spot(f, code, r, num(1)))]
    }, vec![(Cells.ty(), R)]));
}

// Generated programs.

/// What a variable or a parameter holds.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Shape {
    One(K),
    Line(K, u32),
    Cut(K),
}
use Shape::*;

impl Shape {
    fn ty(self) -> Ty {
        match self {
            One(k) => k.ty(),
            Line(k, n) => array(k, n),
            Cut(k) => slice(k),
        }
    }
    fn parts(self) -> Option<K> {
        match self {
            Line(k, _) | Cut(k) => Some(k),
            One(Cells) => Some(Opt),
            One(_) => None,
        }
    }
}

/// A place of known shape.
#[derive(Clone)]
struct Spot {
    p: Place,
    s: Shape,
    writable: bool,
}

struct Slices<'d> {
    f: FnBuilder,
    dice: &'d mut Dice,
    slip: u64,
    sigs: &'d [Vec<(Shape, ParamMode)>],
    me: usize,
    /// Containers, elements and other places that checks admit here.
    spots: Vec<Spot>,
    /// Places with a checked payload.
    full: Vec<Place>,
    sizes: Vec<LocalId>,
    flags: Vec<LocalId>,
    names: usize,
    loops: usize,
}

const KINDS: [K; 6] = [Byte, Opt, Opt, Pair, Cells, Cell];

/// Whether one place contains the other, as far as names tell.
fn nested(a: &Place, b: &Place) -> bool {
    a.local == b.local && a.proj.iter().zip(&b.proj).all(|(x, y)| x == y)
}

impl Slices<'_> {
    fn slips(&mut self) -> bool {
        self.dice.chance(self.slip)
    }
    fn some(&mut self, good: impl Fn(&Spot) -> bool) -> Option<Spot> {
        let all: Vec<&Spot> = self.spots.iter().filter(|s| good(s)).collect();
        // Later places are more specific.
        let n = all.len();
        (n > 0).then(|| all[n - 1 - self.dice.below(n).min(self.dice.below(n))].clone())
    }
    fn number(&mut self) -> Operand {
        if self.sizes.is_empty() || self.dice.chance(60) { num((self.dice.below(5) / 2) as i128) } else { copy(self.dice.one(&self.sizes)) }
    }
    fn add(&mut self, p: Place, s: Shape, writable: bool) {
        self.spots.push(Spot { p, s, writable });
    }
    /// Checks an index, and admits the element.
    fn index(&mut self, code: &mut Block) {
        let whole = |p: &Place| !matches!(p.proj.last(), Some(Proj::Range(..)));
        let Some(c) = self.some(|s| s.s.parts().is_some() && s.p.proj.len() < 3 && whole(&s.p)) else { return };
        let k = c.s.parts().unwrap();
        let i = self.number();
        if self.slips() {
            // An unchecked name, or a name checked for another place.
            let l = if self.dice.chance(50) || self.sizes.is_empty() {
                let t = self.f.temp(size());
                let other = self.some(|s| s.s.parts().is_some() && whole(&s.p)).unwrap();
                code.push(bounds_check(t, i, other.p));
                t
            } else {
                self.dice.one(&self.sizes)
            };
            self.add(pl_index(c.p, l), One(k), c.writable);
        } else {
            let p = spot(&mut self.f, code, c.p, i);
            self.add(p, One(k), c.writable);
        }
    }
    fn range(&mut self, code: &mut Block) {
        let Some(c) = self.some(|s| s.s.parts().is_some() && !matches!(s.p.proj.last(), Some(Proj::Range(..)))) else { return };
        let k = c.s.parts().unwrap();
        let hi = if self.dice.chance(50) {
            let n = self.f.temp(size());
            code.push(let_(n, Rvalue::Len(c.p.clone())));
            self.sizes.push(n);
            copy(n)
        } else {
            self.number()
        };
        let lo = if self.dice.chance(50) { num(self.dice.below(2) as i128) } else { self.number() };
        let (a, b) = (self.f.temp(size()), self.f.temp(size()));
        code.push(range_check(c.p.clone(), lo, hi, a, b));
        let p = match (self.slips(), self.dice.below(3)) {
            (true, 0) => range(c.p, b, a),
            (true, 1) if !self.sizes.is_empty() => range(c.p, a, self.dice.one(&self.sizes)),
            (true, _) => {
                let other = self.some(|s| s.s.parts() == Some(k)).unwrap();
                // A range has no ranges of its own.
                let mut p = other.p;
                p.proj.retain(|x| !matches!(x, Proj::Range(..)));
                range(p, a, b)
            }
            _ => range(c.p, a, b),
        };
        self.add(p, Cut(k), c.writable);
    }
    fn byte(&mut self) -> Operand {
        int(self.dice.below(9) as i128)
    }
    fn load(&mut self, code: &mut Block, p: Place) {
        let t = self.f.temp(byte());
        code.push(let_(t, Rvalue::Load(p)));
    }
    /// Reads or writes a place that is not a container.
    fn touch(&mut self, code: &mut Block) {
        let Some(c) = self.some(|s| matches!(s.s, One(k) if k != Cells)) else { return };
        let One(k) = c.s else { return };
        let write = c.writable && self.dice.chance(60) || self.slips();
        let forgets = !self.slips();
        match k {
            Byte if write => code.push(assign(c.p, self.byte())),
            Byte => self.load(code, c.p),
            Cell if write => code.push(assign(pl_deref(c.p), self.byte())),
            Cell => self.load(code, pl_deref(c.p)),
            Pair => {
                let p = pl_deref(field(c.p, self.dice.below(2) as u32));
                if write { code.push(assign(p, self.byte())) } else { self.load(code, p) }
            }
            Opt => {
                let known = self.full.contains(&c.p) || self.slips();
                if known && self.dice.chance(60) {
                    if write { code.push(assign(payload(c.p), self.byte())) } else { self.load(code, payload(c.p)) }
                } else if write {
                    if self.slips() {
                        code.push(drop_(c.p.clone()));
                    } else {
                        wipe(&mut self.f, code, c.p.clone());
                    }
                    if forgets {
                        self.forget(&c.p);
                    }
                } else {
                    code.push(variant_check(c.p.clone(), 1));
                    self.full.push(c.p);
                }
            }
            _ => {}
        }
    }
    /// Checked payloads that a write to `p` may end.
    fn forget(&mut self, p: &Place) {
        self.full.retain(|q| q.local != p.local);
    }
    fn call(&mut self, code: &mut Block) {
        let last = self.sigs.len() - 1;
        if self.me == last && !self.dice.chance(30) {
            return;
        }
        let k = if self.me == last || self.me > 0 && self.dice.chance(15) { self.me } else { self.me + 1 + self.dice.below(last - self.me) };
        if self.dice.chance(60) {
            for _ in 0..1 + self.dice.below(3) {
                if self.dice.chance(50) { self.index(code) } else { self.range(code) }
            }
        }
        let mut args = vec![];
        let mut used: Vec<(Place, bool)> = vec![];
        for (s, mode) in &self.sigs[k] {
            let (s, own) = (*s, *mode == W);
            if *mode == V {
                let Some(l) = (match s {
                    One(Size) if self.sizes.is_empty() => None,
                    One(Size) => Some(self.dice.one(&self.sizes)),
                    _ => Some(self.dice.one(&self.flags)),
                }) else { return };
                args.push(same(l));
                continue;
            }
            let (slip, seen) = (self.slips(), used.clone());
            let clear = |p: &Place| slip || seen.iter().all(|(q, o)| !(*o || own) || !nested(p, q));
            let fits = |g: &mut Self| match s {
                Cut(k) => g.some(|x| x.s.parts() == Some(k) && (x.writable || !own || slip) && clear(&x.p)),
                _ => g.some(|x| x.s == s && (x.writable || !own || slip) && clear(&x.p)),
            };
            // Loans of one container are the interesting ones.
            let roots: Vec<LocalId> = used.iter().map(|(p, _)| p.local).collect();
            let mut found = fits(self);
            for _ in 0..3 {
                if found.as_ref().is_none_or(|x| roots.is_empty() || roots.contains(&x.p.local)) {
                    break;
                }
                found = fits(self);
            }
            if s == One(Byte) && self.dice.chance(40) && !self.full.is_empty() {
                let p = self.dice.below(self.full.len());
                let p = payload(self.full[p].clone());
                let writable = self.spots.iter().any(|x| x.p.local == p.local && x.writable);
                if clear(&p) && (writable || !own) {
                    found = Some(Spot { p, s, writable });
                }
            }
            let Some(x) = found else { return };
            used.push((x.p.clone(), own));
            args.push(if own { Arg::Mut(x.p) } else { Arg::Shared(x.p) });
        }
        code.push(go(None, k as u32, args));
        if !self.slips() {
            for (p, own) in used {
                if own {
                    self.forget(&p);
                }
            }
        }
    }
    /// A block whose checks end with it.
    fn inner(&mut self, depth: usize) -> Block {
        let (n, m) = (self.spots.len(), self.sizes.len());
        let code = self.block(depth, 3);
        if !self.slips() {
            self.spots.truncate(n);
            self.sizes.truncate(m);
        }
        code
    }
    fn block(&mut self, depth: usize, most: usize) -> Block {
        let mut code = vec![];
        for _ in 0..1 + self.dice.below(most) {
            match self.dice.below(20) {
                0..=4 => self.index(&mut code),
                5..=8 => self.range(&mut code),
                9..=13 => self.touch(&mut code),
                14..=17 => self.call(&mut code),
                18 if depth > 0 => {
                    let before = self.full.clone();
                    let yes = self.inner(depth - 1);
                    let after = std::mem::replace(&mut self.full, before);
                    let no = if self.dice.chance(50) { self.inner(depth - 1) } else { vec![] };
                    if !self.slips() {
                        self.full.retain(|p| after.contains(p));
                    }
                    let c = self.dice.one(&self.flags);
                    code.push(if_(copy(c), yes, no));
                }
                19 if depth > 0 && self.loops == 0 => self.each(&mut code, depth - 1),
                _ => self.index(&mut code),
            }
        }
        code
    }
    /// A loop over the indices of a container.
    fn each(&mut self, code: &mut Block, depth: usize) {
        let Some(c) = self.some(|s| s.s.parts().is_some() && !matches!(s.p.proj.last(), Some(Proj::Range(..)))) else { return };
        self.loops += 1;
        self.names += 1;
        let i = self.f.local_mut(&format!("i{}", self.names), size());
        let (n, on, j) = (self.f.temp(size()), self.f.temp(Ty::Bool), self.f.temp(size()));
        if !self.slips() {
            self.full.clear();
        }
        let (many, sizes) = (self.spots.len(), self.sizes.len());
        let mut body = vec![];
        let e = spot(&mut self.f, &mut body, c.p.clone(), copy(i));
        self.add(e, One(c.s.parts().unwrap()), c.writable);
        body.extend(self.block(depth, 4));
        body.extend([let_(j, bin(BinOp::Add, copy(i), num(1))), assign(pl(i), copy(j))]);
        self.spots.truncate(many);
        self.sizes.truncate(sizes);
        if !self.slips() {
            self.full.clear();
        }
        let head = vec![let_(n, Rvalue::Len(c.p)), let_(on, bin(BinOp::Lt, copy(i), copy(n)))];
        code.extend([let_(i, use_(num(0))), while_(head, copy(on), vec![], vec![], body)]);
        self.loops -= 1;
    }
}

fn piece(dice: &mut Dice, sigs: &[Vec<(Shape, ParamMode)>], me: usize, slip: u64) -> Func {
    let ret = if me == 0 { sigs[0][0].0.ty() } else { Ty::Unit };
    let mut f = FnBuilder::new(M, &format!("f{me}"), ret);
    f.without_termination().public();
    let ids: Vec<LocalId> = sigs[me].iter().enumerate().map(|(i, (s, m))| f.param(&format!("p{i}"), s.ty(), *m)).collect();
    let mut g = Slices { f, dice, slip, sigs, me, spots: vec![], full: vec![], sizes: vec![], flags: vec![], names: 0, loops: 0 };
    let mut code = vec![];
    let mut own = vec![];
    for (id, (s, m)) in ids.iter().zip(&sigs[me]) {
        match (s, *m) {
            (One(Size), _) => g.sizes.push(*id),
            (One(Flag), _) => g.flags.push(*id),
            (_, V) => {
                let x = g.f.local_mut(&format!("x{}", own.len()), s.ty());
                let plain = matches!(s, Line(k, _) if k.plain());
                code.push(let_(x, use_(if plain { copy(*id) } else { mov(*id) })));
                g.add(pl(x), *s, true);
                own.push((x, plain));
            }
            _ => g.add(pl(*id), *s, *m == W),
        }
    }
    code.extend(g.block(2, if me == 0 { 9 } else { 6 }));
    if me == 0 {
        for (x, plain) in &own[1..] {
            if !plain {
                code.push(drop_(pl(*x)));
            }
        }
        code.push(ret_of(&own[0]));
    } else {
        code.push(ret_unit());
    }
    g.f.finish(code)
}
fn ret_of((x, plain): &(LocalId, bool)) -> Stmt {
    ret(if *plain { copy(*x) } else { mov(*x) })
}

/// The first function owns two arrays. The others borrow.
fn assembly(dice: &mut Dice, slip: u64) -> Group {
    let first = dice.one(&KINDS);
    let kinds = [first, if dice.chance(50) { first } else { dice.one(&KINDS) }];
    let lengths = [2 + dice.below(3) as u32, 1 + dice.below(4) as u32];
    let mut sigs = vec![vec![(Line(kinds[0], lengths[0]), V), (Line(kinds[1], lengths[1]), V)]];
    sigs[0].extend([(One(Size), V); 4]);
    sigs[0].extend([(One(Flag), V); 2]);
    for _ in 0..1 + dice.below(3) {
        let mut sig = vec![];
        for _ in 0..1 + dice.below(4) {
            let k = dice.one(&kinds);
            let inner = if k == Cells { Opt } else { k };
            let s = match dice.below(10) {
                0..=5 => Cut(k),
                6 => Cut(inner),
                7 => One(inner),
                8 => One(if k == Opt { Byte } else { k }),
                _ => Line(kinds[0], lengths[0]),
            };
            sig.push((s, dice.one(&[R, W, W])));
        }
        sig.extend([(One(Size), V), (One(Size), V), (One(Flag), V)]);
        sigs.push(sig);
    }
    let fns = (0..sigs.len()).map(|k| piece(dice, &sigs, k, slip)).collect();
    let rows = (0..8)
        .map(|r| {
            let mut row: Vec<Value> = (0..2)
                .map(|k| Value::Array((0..lengths[k]).map(|i| kinds[k].value(r + i as usize, (10 + 40 * k as i128) + 4 * i as i128)).collect()))
                .collect();
            let mut sizes: Vec<i128> = (0..4).map(|_| dice.below(lengths[0] as usize + 1) as i128).collect();
            if dice.chance(75) {
                sizes.sort();
            }
            row.extend(sizes.into_iter().map(at));
            row.extend([0, 1].map(|_| Value::Bool(dice.chance(50))));
            row
        })
        .collect();
    Group { fns, depth: 5, rows }
}

fn main() {
    let args: Vec<_> = env::args_os().skip(1).collect();
    let folder = Path::new(&args[0]);
    assert_eq!(args[1].to_str(), Some("slices"), "the only family is slices");
    // The last argument is the number of generated batches.
    let count = args[2].to_str().unwrap().parse().unwrap();
    slices(&Cases { folder });
    let mut dice = Dice(20_261_223);
    for k in 0..count {
        let mut batch = Batch::new(folder, &format!("slices_{k:03}"), types);
        for _ in 0..3 {
            batch.add(assembly(&mut dice, [0, 4, 8, 13][k % 4]));
        }
        batch.write();
    }
}
