//! Loans of parts of a local through the real validator and interpreter.
//! The generator and the record format are those of `data_call.rs`.

use makoto_core::*;
use makoto_interp::Value;
use makoto_validate::build::*;
use std::{env, path::Path};

#[allow(dead_code)]
#[path = "data_call.rs"]
mod calls;
use calls::*;

fn opt() -> Ty {
    Opt.ty()
}
fn lent(p: Place) -> Arg {
    Arg::Mut(p)
}
fn half(l: LocalId, k: u32) -> Place {
    pl_field(l, &[k])
}
fn seen(p: Place) -> Arg {
    Arg::Shared(p)
}

/// Two optional boxes and two indices in locals, both checked.
struct Two {
    x: LocalId,
    i: LocalId,
    j: LocalId,
    out: LocalId,
}

impl Two {
    fn at(&self, k: LocalId) -> Place {
        pl_index(pl(self.x), k)
    }
    fn first(&self) -> Place {
        self.at(self.i)
    }
    fn second(&self) -> Place {
        self.at(self.j)
    }
}

/// Every pair of indices below three.
fn pairs(v: impl Fn() -> Value) -> Vec<Vec<Value>> {
    (0..3).flat_map(|i| (0..3).map(move |j| (i, j))).map(|(i, j)| vec![v(), at(i), at(j)]).collect()
}

/// Runs `mid` between the checks of the indices and the return of a byte.
fn within(t: Ty, mid: impl FnOnce(&Two) -> Block) -> Func {
    func(0, &[(t.clone(), V), (Size.ty(), V), (Size.ty(), V)], u8(), |f, p| {
        let x = f.local_mut("x", t);
        let two = Two { x, i: f.temp(Size.ty()), j: f.temp(Size.ty()), out: f.temp(u8()) };
        let mut code = vec![
            let_(x, use_(mov(p[0]))),
            bounds_check(two.i, copy(p[1]), pl(x)),
            bounds_check(two.j, copy(p[2]), pl(x)),
        ];
        code.extend(mid(&two));
        code.extend([drop_(pl(x)), ret(copy(two.out))]);
        code
    })
}
fn u8() -> Ty {
    Byte.ty()
}
fn give_out(t: &Two) -> Stmt {
    let_(t.out, use_(int(7)))
}

/// Empties each option behind its loan.
fn clear(k: usize, n: usize) -> Func {
    func(k, &vec![(opt(), W); n], Ty::Unit, |f, x| {
        let mut code = vec![];
        for l in x {
            let t = f.temp(opt());
            code.extend([drop_(pl(*l)), let_(t, Rvalue::None), assign(pl(*l), mov(t))]);
        }
        code.push(ret_unit());
        code
    })
}
fn idle(k: usize, params: &[(Ty, ParamMode)]) -> Func {
    func(k, params, Ty::Unit, |_, _| vec![ret_unit()])
}
/// Stores into the box behind its loan.
fn store(k: usize) -> Func {
    func(k, &[(Cell.ty(), W)], Ty::Unit, |_, x| vec![assign(pl_deref(pl(x[0])), int(9)), ret_unit()])
}

fn places(cases: &Cases) {
    let cells = || pairs(|| Cells.value(0, 10));
    let full = || pairs(|| Value::Array(vec![some(held(10)), some(held(11))]));
    let one = |args: fn(&Two) -> Vec<Arg>| within(Cells.ty(), move |t| vec![go(None, 1, args(t)), give_out(t)]);

    // Two loans of elements. With equal indices the obligation does not hold.
    cases.put("place_two", 3, cells(), vec![one(|t| vec![lent(t.first()), lent(t.second())]), clear(1, 2)]);
    cases.put("place_shared_two", 3, cells(), vec![
        one(|t| vec![seen(t.first()), lent(t.second())]),
        idle(1, &[(opt(), R), (opt(), W)]),
    ]);
    cases.put("place_two_shared", 3, cells(), vec![
        one(|t| vec![lent(t.first()), seen(t.second())]),
        idle(1, &[(opt(), W), (opt(), R)]),
    ]);
    // No obligation: both loans only read.
    cases.put("place_both_shared", 3, cells(), vec![
        one(|t| vec![seen(t.first()), seen(t.second())]),
        idle(1, &[(opt(), R), (opt(), R)]),
    ]);
    // One index, and the whole array.
    cases.put("place_same_index", 3, cells(), vec![one(|t| vec![lent(t.first()), lent(t.first())]), clear(1, 2)]);
    cases.put("place_and_root", 3, cells(), vec![
        one(|t| vec![lent(t.first()), seen(pl(t.x))]),
        idle(1, &[(opt(), W), (Cells.ty(), R)]),
    ]);
    cases.put("place_and_index", 3, cells(), vec![
        one(|t| vec![lent(t.first()), Arg::Value(copy(t.i))]),
        idle(1, &[(opt(), W), (Size.ty(), V)]),
    ]);
    // Different fields of elements with equal indices share nothing, but the
    // obligation is about the indices.
    let rows = || pairs(|| Value::Array(vec![Pair.value(0, 10), Pair.value(0, 20)]));
    let field = |p: Place, k| Place { proj: p.proj.into_iter().chain([Proj::Field(k)]).collect(), ..p };
    cases.put("place_two_fields", 3, rows(), vec![
        within(two(Pair.ty()), move |t| {
            vec![go(None, 1, vec![lent(field(t.first(), 0)), lent(field(t.second(), 1))]), give_out(t)]
        }),
        func(1, &[(Cell.ty(), W), (Cell.ty(), W)], Ty::Unit, |_, x| {
            vec![assign(pl_deref(pl(x[0])), int(1)), assign(pl_deref(pl(x[1])), int(2)), ret_unit()]
        }),
    ]);

    // A check of an element ends with a loan of an element of any other name.
    let payload = |t: &Two| pl_deref(pl_payload(t.first(), 1, 0));
    let checked = |mid: fn(&Two) -> Block| within(Cells.ty(), move |t| {
        let mut code = vec![variant_check(t.first(), 1)];
        code.extend(mid(t));
        code.push(let_(t.out, Rvalue::Load(payload(t))));
        code
    });
    cases.put("place_check_ended", 3, full(), vec![checked(|t| vec![go(None, 1, vec![lent(t.first())])]), clear(1, 1)]);
    cases.put("place_check_other", 3, full(), vec![checked(|t| vec![go(None, 1, vec![lent(t.second())])]), clear(1, 1)]);
    cases.put("place_check_root", 3, full(), vec![
        checked(|t| vec![go(None, 1, vec![lent(pl(t.x))])]),
        func(1, &[(Cells.ty(), W)], Ty::Unit, |f, x| {
            let (a, b, r) = (f.temp(opt()), f.temp(opt()), f.temp(Cells.ty()));
            vec![
                let_(a, Rvalue::None),
                let_(b, Rvalue::None),
                let_(r, Rvalue::Array(vec![mov(a), mov(b)])),
                drop_(pl(x[0])),
                assign(pl(x[0]), mov(r)),
                ret_unit(),
            ]
        }),
    ]);
    cases.put("place_check_deeper", 4, full(), vec![
        checked(|t| vec![go(None, 1, vec![lent(t.second())])]),
        func(1, &[(opt(), W)], Ty::Unit, |_, x| vec![go(None, 2, vec![lend(x[0])]), ret_unit()]),
        clear(2, 1),
    ]);
    cases.put("place_check_again", 3, full(), vec![
        checked(|t| vec![go(None, 1, vec![lent(t.second())]), variant_check(t.first(), 1)]),
        clear(1, 1),
    ]);
    cases.put("place_check_shared", 3, full(), vec![
        checked(|t| vec![go(None, 1, vec![seen(t.second())])]),
        idle(1, &[(opt(), R)]),
    ]);
    // The payload is lent, so the variant stays.
    cases.put("place_payload", 3, full(), vec![
        checked(|t| vec![go(None, 1, vec![lent(pl_payload(t.first(), 1, 0))])]),
        store(1),
    ]);
    // The check of the second element still holds for the second argument.
    cases.put("place_two_depths", 3, full(), vec![
        within(Cells.ty(), |t| {
            let args = vec![lent(t.first()), lent(pl_payload(t.second(), 1, 0))];
            vec![variant_check(t.second(), 1), go(None, 1, args), give_out(t)]
        }),
        func(1, &[(opt(), W), (Cell.ty(), W)], Ty::Unit, |f, x| {
            let t = f.temp(opt());
            vec![drop_(pl(x[0])), let_(t, Rvalue::None), assign(pl(x[0]), mov(t)), assign(pl_deref(pl(x[1])), int(8)), ret_unit()]
        }),
    ]);
    // Without a check, or with a part dropped under another name.
    cases.put("place_no_check", 3, full(), vec![
        within(Cells.ty(), |t| vec![go(None, 1, vec![lent(pl_payload(t.first(), 1, 0))]), give_out(t)]),
        store(1),
    ]);
    cases.put("place_dropped_other", 3, full(), vec![
        within(Cells.ty(), |t| {
            let r = vec![drop_(t.first()), go(None, 1, vec![seen(t.second())])];
            r.into_iter().chain([give_out(t)]).collect()
        }),
        idle(1, &[(opt(), R)]),
    ]);

    // Fields of a struct, and the inside of a box.
    let pair = || vec![vec![Pair.value(0, 10)]];
    let halves = |mid: fn(LocalId) -> Block| func(0, &[(Pair.ty(), V)], Ty::Unit, |f, p| {
        let x = f.local_mut("x", Pair.ty());
        let mut code = vec![let_(x, use_(mov(p[0])))];
        code.extend(mid(x));
        code.push(ret_unit());
        code
    });
    let both = || idle(1, &[(Cell.ty(), W), (Cell.ty(), W)]);
    cases.put("place_fields", 3, pair(), vec![
        halves(|x| vec![go(None, 1, vec![lent(half(x, 0)), lent(half(x, 1))]), drop_(pl(x))]),
        both(),
    ]);
    cases.put("place_field_twice", 3, pair(), vec![
        halves(|x| vec![go(None, 1, vec![lent(half(x, 0)), lent(half(x, 0))]), drop_(pl(x))]),
        both(),
    ]);
    cases.put("place_field_moved", 3, pair(), vec![
        halves(|x| vec![go(None, 1, vec![lent(half(x, 0)), give(x)])]),
        func(1, &[(Cell.ty(), W), (Pair.ty(), V)], Ty::Unit, |_, x| vec![drop_(pl(x[1])), ret_unit()]),
    ]);
    cases.put("place_field_left", 3, pair(), vec![
        halves(|x| vec![drop_(half(x, 0)), go(None, 1, vec![lent(half(x, 1))]), drop_(half(x, 1))]),
        store(1),
    ]);
    cases.put("place_field_gone", 3, pair(), vec![
        halves(|x| vec![drop_(half(x, 0)), go(None, 1, vec![lent(half(x, 0))]), drop_(half(x, 1))]),
        store(1),
    ]);
    cases.put("place_inside_box", 3, vec![vec![held(10)]], vec![
        func(0, &[(Cell.ty(), V)], Cell.ty(), |f, p| {
            let x = f.local_mut("x", Cell.ty());
            vec![let_(x, use_(mov(p[0]))), go(None, 1, vec![lent(pl_deref(pl(x)))]), ret(mov(x))]
        }),
        func(1, &[(u8(), W)], Ty::Unit, |_, x| vec![assign(pl(x[0]), int(4)), ret_unit()]),
    ]);
}

fn main() {
    let args: Vec<_> = env::args_os().skip(1).collect();
    let folder = Path::new(&args[0]);
    assert_eq!(args[1].to_str(), Some("loans"), "the only family is loans");
    // The last argument is the number of generated batches of each family.
    let count = args[2].to_str().unwrap().parse().unwrap();
    let cases = Cases { folder };
    cases.roots();
    places(&cases);
    mixed(folder, Family::Roots, count);
    mixed(folder, Family::Places, count);
}
