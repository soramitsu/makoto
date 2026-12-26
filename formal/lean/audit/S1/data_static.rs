//! Ownership programs through the real validator and interpreter.
//! Run in a disposable source tree. A seeded generator tracks which boxes are
//! live and sometimes ignores what it knows, so its programs fall on both sides
//! of the rules for joins, drops of parts, loops and switch bindings. Programs
//! that the validator accepts and refuses are written to separate batches.
use makoto_core::*;
use makoto_interp::{Error, Interpreter, Outcome, ResourceLimit, Value};
use makoto_validate::build::*;
use serde_json::{Value as Json, json};
use std::{collections::BTreeSet, env, fs, path::Path};

const M: &str = "main";

fn owner(t: Ty) -> Ty {
    Ty::Box(Box::new(t))
}
fn maybe(t: Ty) -> Ty {
    Ty::Option(Box::new(t))
}
fn two(t: Ty) -> Ty {
    Ty::Array(Box::new(t), 2)
}
fn byte() -> Ty {
    Ty::Int(IntTy::U8)
}
fn size() -> Ty {
    Ty::Int(IntTy::Usize)
}
fn cell() -> Ty {
    owner(byte())
}
fn u(n: i128) -> Value {
    Value::int(n, IntTy::U8)
}
fn at(n: i128) -> Value {
    Value::int(n, IntTy::Usize)
}
fn held(n: i128) -> Value {
    Value::Box(Box::new(u(n)))
}
fn some(v: Value) -> Value {
    Value::Option(Some(Box::new(v)))
}
fn none() -> Value {
    Value::Option(None)
}
fn bind(k: u32, xs: Vec<Option<LocalId>>) -> Pattern {
    Pattern::Bind { variant: k, binds: xs }
}

fn show(v: &Value) -> Json {
    let all = |xs: &[Value]| xs.iter().map(show).collect::<Vec<_>>();
    match v {
        Value::Unit => json!([0]),
        Value::Bool(b) => json!([1, b]),
        Value::Int(n, t) => json!([2, n.to_string(), format!("{t:?}")]),
        Value::Struct(t, xs) => json!([3, t.0, all(xs)]),
        Value::Array(xs) => json!([4, all(xs)]),
        Value::Box(x) => json!([5, show(x)]),
        Value::Option(None) => json!([6]),
        Value::Option(Some(x)) => json!([7, show(x)]),
        Value::Enum(t, k) => json!([8, t.0, k, []]),
        Value::Variant(t, k, xs) => json!([8, t.0, k, all(xs)]),
        other => panic!("outside the experiment: {other:?}"),
    }
}

/// The codes of a refusal, or the outcome of every row.
fn judge(p: &Program, f: FnId, rows: &[Vec<Value>]) -> Result<Vec<Json>, BTreeSet<String>> {
    let vm = match Interpreter::new(p) {
        Ok(vm) => vm,
        Err(Error::IllFormed(ds)) => return Err(ds.iter().map(|d| d.code.to_string()).collect()),
        Err(e) => panic!("{e}"),
    };
    let one = |args: &Vec<Value>| match vm.run_function_batch(f, &[(args.clone(), Vec::new())]) {
        Err(e) => json!(["internal", e.to_string(), 0]),
        Ok(runs) => {
            let run = &runs[0];
            if let Some(broken) = run.conformance.first() {
                return json!(["internal", broken.reason, 0]);
            }
            match &run.outcome {
                Outcome::Returned(v) => json!(["return", show(v), run.steps]),
                Outcome::Fault(x) => json!([x.class.name(), x.site.0, run.steps]),
                Outcome::ResourceLimit(ResourceLimit::Steps(_)) => json!(["limit", 0, run.steps]),
                other => panic!("{other:?}"),
            }
        }
    };
    Ok(rows.iter().map(one).collect())
}

/// Functions that share their types and their input rows.
struct Batch<'a> {
    folder: &'a Path,
    name: String,
    types: fn() -> ProgramBuilder,
    rows: Vec<Vec<Value>>,
    accepted: Vec<(Func, Json)>,
    refused: Vec<(Func, Json)>,
}

impl<'a> Batch<'a> {
    fn new(folder: &'a Path, name: &str, types: fn() -> ProgramBuilder, rows: Vec<Vec<Value>>) -> Self {
        Batch { folder, name: name.into(), types, rows, accepted: vec![], refused: vec![] }
    }

    /// The validator judges each function in a program of its own.
    fn add(&mut self, f: Func) {
        let mut b = (self.types)();
        let id = b.add_fn(f.clone());
        match judge(&b.finish(), id, &self.rows) {
            Ok(runs) => self.accepted.push((f, json!(runs))),
            Err(codes) => self.refused.push((f, json!(codes))),
        }
    }

    fn write(&self) {
        let rows: Vec<Vec<Json>> = self.rows.iter().map(|r| r.iter().map(show).collect()).collect();
        for (side, list) in [("accepted", &self.accepted), ("refused", &self.refused)] {
            if list.is_empty() {
                continue;
            }
            let mut b = (self.types)();
            let all: Vec<_> = list.iter().map(|(f, seen)| json!([b.add_fn(f.clone()).0, seen])).collect();
            let p = b.finish();
            // Together the functions get the same verdict as alone.
            assert_eq!(Interpreter::new(&p).is_ok(), side == "accepted", "{}", self.name);
            let put = |ext: &str, x: &Json| {
                let path = self.folder.join(format!("{}.{ext}", self.name));
                fs::write(path, serde_json::to_vec(x).unwrap()).unwrap();
            };
            put(&format!("{side}.json"), &serde_json::to_value(&p).unwrap());
            put(&format!("{side}.seen"), &json!([rows, all]));
        }
    }
}

struct Dice(u64);

impl Dice {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    fn chance(&mut self, percent: u64) -> bool {
        self.next() % 100 < percent
    }
}

/// The boxes that the generator believes to be live. `l` and `r` are the
/// fields of one struct, `w` the array of options.
#[derive(Clone, Copy, PartialEq, Debug)]
struct Live {
    a: bool,
    b: bool,
    l: bool,
    r: bool,
    o: bool,
    e: bool,
}

const DEAD: Live = Live { a: false, b: false, l: false, r: false, o: false, e: false };

#[derive(Clone, Copy, PartialEq)]
enum Exit {
    Fall,
    Leave(u32),
    Again(u32),
    Return,
}

struct Gen<'d> {
    f: FnBuilder,
    dice: &'d mut Dice,
    /// Percentage of decisions that ignore the tracked state.
    slip: u64,
    pair: TypeId,
    parcel: TypeId,
    a: LocalId,
    b: LocalId,
    q: LocalId,
    o: LocalId,
    e: LocalId,
    w: LocalId,
    z: LocalId,
    n: LocalId,
    /// Two checked indices of `w` and two of `z`.
    boxes: [LocalId; 2],
    checked: [LocalId; 2],
    raw: [LocalId; 2],
    flags: [LocalId; 3],
    /// State at each enclosing loop head, outermost first.
    heads: Vec<Live>,
}

const PAIR: TypeId = TypeId(0);
const PARCEL: TypeId = TypeId(1);

fn types() -> ProgramBuilder {
    let mut b = ProgramBuilder::new("static");
    let s = b.add_struct(M, "Pair", &[("l", cell()), ("r", cell())], false);
    let e = b.add_payload_enum(M, "Parcel", &[("Zero", vec![]), ("One", vec![cell()]), ("Two", vec![cell(), byte(), cell()])]);
    assert_eq!((s, e), (PAIR, PARCEL));
    b
}

fn rows() -> Vec<Vec<Value>> {
    let pair = |x, y| Value::Struct(PAIR, vec![held(x), held(y)]);
    let parcel = |k: usize| match k % 3 {
        0 => Value::variant(PARCEL, 2, vec![held(41), u(5), held(42)]),
        1 => Value::variant(PARCEL, 1, vec![held(43)]),
        _ => Value::variant(PARCEL, 0, vec![]),
    };
    (0..8usize)
        .map(|k| {
            let full = k % 3 != 2;
            vec![
                held(10),
                held(11),
                pair(20, 21),
                if k % 2 == 0 { some(held(30)) } else { none() },
                parcel(k),
                Value::Array(vec![some(held(50)), if full { some(held(51)) } else { none() }]),
                Value::Array(vec![some(u(60)), if full { some(u(61)) } else { none() }]),
                at(i128::from(k >= 4)),
                at(i128::from(k % 4 >= 2)),
                Value::Bool(k & 1 != 0),
                Value::Bool(k & 2 != 0),
                Value::Bool(k & 4 != 0),
            ]
        })
        .collect()
}

fn generate(name: &str, dice: &mut Dice, slip: u64) -> Func {
    let ob = || maybe(cell());
    let mut f = FnBuilder::new(M, name, ob());
    f.without_termination().public();
    let v = ParamMode::Value;
    let given = [
        f.param("pa", cell(), v),
        f.param("pb", cell(), v),
        f.param("pq", Ty::Struct(PAIR), v),
        f.param("po", ob(), v),
        f.param("pe", Ty::Enum(PARCEL), v),
        f.param("pw", two(ob()), v),
        f.param("pz", two(maybe(byte())), v),
    ];
    let raw = [f.param("i", size(), v), f.param("j", size(), v)];
    let flags = ["c", "d", "g"].map(|x| f.param(x, Ty::Bool, v));
    let a = f.local_mut("a", cell());
    let b = f.local_mut("b", cell());
    let q = f.local_mut("q", Ty::Struct(PAIR));
    let o = f.local_mut("o", ob());
    let e = f.local_mut("e", Ty::Enum(PARCEL));
    let w = f.local_mut("w", two(ob()));
    let z = f.local_mut("z", two(maybe(byte())));
    let n = f.local_mut("n", byte());
    let boxes = [f.temp(size()), f.temp(size())];
    let checked = [f.temp(size()), f.temp(size())];
    let mut g = Gen {
        f, dice, slip, pair: PAIR, parcel: PARCEL, a, b, q, o, e, w, z, n, boxes, checked, raw, flags, heads: vec![],
    };
    let mut code: Block = [a, b, q, o, e, w].iter().zip(given).map(|(x, y)| let_(*x, use_(mov(y)))).collect();
    code.push(let_(z, use_(copy(given[6]))));
    code.push(let_(n, use_(cint(0, IntTy::U8))));
    for (on, dst) in [(w, boxes), (z, checked)] {
        for k in 0..2 {
            code.push(bounds_check(dst[k], copy(raw[k]), pl(on)));
        }
    }
    let mut st = Live { a: true, b: true, l: true, r: true, o: true, e: true };
    code.extend(g.block(&mut st, 3, Exit::Return, true));
    g.f.finish(code)
}

impl Gen<'_> {
    fn slips(&mut self) -> bool {
        self.dice.chance(self.slip)
    }

    /// Whether an operation that needs `ready` may be emitted.
    fn allow(&mut self, ready: bool) -> bool {
        ready || self.slips()
    }

    fn half(&self, i: usize) -> Place {
        pl_field(self.q, &[i as u32])
    }

    /// Drop everything outside the target. Refill what can be made from nothing.
    fn settle(&mut self, st: &mut Live, to: Live) -> Block {
        let mut out = vec![];
        for (live, keep, x) in [(st.a, to.a, self.a), (st.b, to.b, self.b)] {
            if live && !keep && !self.slips() {
                out.push(drop_(pl(x)));
            }
        }
        if st.l && st.r && !to.l && !to.r && self.dice.chance(60) {
            if !self.slips() {
                out.push(drop_(pl(self.q)));
            }
        } else {
            for (i, live, keep) in [(0, st.l, to.l), (1, st.r, to.r)] {
                if live && !keep && !self.slips() {
                    out.push(drop_(self.half(i)));
                }
            }
        }
        if st.o && !to.o && !self.slips() {
            out.push(drop_(pl(self.o)));
        }
        if st.e && !to.e && !self.slips() {
            out.push(drop_(pl(self.e)));
        }
        if !st.o && to.o && !self.slips() {
            let t = self.f.temp(maybe(cell()));
            out.extend([let_(t, Rvalue::None), assign(pl(self.o), mov(t))]);
        }
        if !st.e && to.e && !self.slips() {
            let t = self.f.temp(Ty::Enum(self.parcel));
            out.extend([let_(t, variant(self.parcel, 0, vec![])), assign(pl(self.e), mov(t))]);
        }
        *st = to;
        out
    }

    /// Boxes that must be live again at the head of the innermost loop.
    fn spare(&self, st: &Live, exit: Exit) -> Live {
        let kept = if exit == Exit::Return { DEAD } else { self.heads.last().copied().unwrap_or(DEAD) };
        Live { a: st.a && !kept.a, b: st.b && !kept.b, l: st.l && !kept.l, r: st.r && !kept.r, o: st.o, e: st.e }
    }

    fn block(&mut self, st: &mut Live, depth: usize, exit: Exit, top: bool) -> Block {
        let mut out = vec![];
        let count = if top { 3 + self.dice.below(4) } else { self.dice.below(4) };
        for _ in 0..count {
            for _ in 0..12 {
                if let Some(code) = self.action(st, depth, exit) {
                    out.extend(code);
                    break;
                }
            }
        }
        match exit {
            Exit::Fall => {}
            Exit::Return => out.extend(self.leave(st)),
            Exit::Leave(d) | Exit::Again(d) => {
                let head = self.heads[self.heads.len() - 1 - d as usize];
                out.extend(self.settle(st, head));
                out.push(if matches!(exit, Exit::Leave(_)) { break_(d) } else { continue_(d) });
            }
        }
        out
    }

    fn leave(&mut self, st: &mut Live) -> Block {
        let mut out = vec![];
        let t = self.f.temp(maybe(cell()));
        let spare = self.w;
        if st.o && self.dice.chance(60) {
            out.push(let_(t, use_(mov(self.o))));
            st.o = false;
        } else if st.a && self.dice.chance(50) {
            out.push(let_(t, Rvalue::Some(mov(self.a))));
            st.a = false;
        } else {
            out.push(let_(t, Rvalue::None));
        }
        out.extend(self.settle(st, DEAD));
        if !self.slips() {
            out.push(drop_(pl(spare)));
        }
        out.push(ret(mov(t)));
        out
    }

    /// The box `x` of a binder goes to a free slot or is dropped.
    fn place(&mut self, st: &mut Live, x: LocalId) -> Block {
        let free = self.slips();
        match self.dice.below(4) {
            0 if !st.a || free => {
                st.a = true;
                vec![assign(pl(self.a), mov(x))]
            }
            1 if !st.b || free => {
                st.b = true;
                vec![assign(pl(self.b), mov(x))]
            }
            2 if st.l != st.r => {
                let i = usize::from(st.l);
                (st.l, st.r) = (true, true);
                vec![assign(self.half(i), mov(x))]
            }
            _ if self.slips() => vec![],
            _ => vec![drop_(pl(x))],
        }
    }

    /// Close several paths so that they agree on what is live.
    fn join(&mut self, st: &mut Live, before: &Live, mut paths: Vec<(Live, Block, Exit)>) -> Vec<Block> {
        let falls: Vec<Live> = paths.iter().filter(|p| p.2 == Exit::Fall).map(|p| p.0).collect();
        let every = |get: fn(&Live) -> bool| falls.iter().all(get);
        let mut to = if falls.is_empty() { *before } else {
            Live { a: every(|s| s.a), b: every(|s| s.b), l: every(|s| s.l), r: every(|s| s.r), o: every(|s| s.o), e: every(|s| s.e) }
        };
        if falls.iter().any(|s| s.o) && self.dice.chance(50) {
            to.o = true;
        }
        if falls.iter().any(|s| s.e) && self.dice.chance(50) {
            to.e = true;
        }
        for (s, code, exit) in &mut paths {
            if *exit == Exit::Fall {
                let more = self.settle(s, to);
                code.extend(more);
            }
        }
        *st = to;
        paths.into_iter().map(|p| p.1).collect()
    }

    /// How a nested path ends. One path always falls through.
    fn ending(&mut self) -> Exit {
        let d = self.heads.len();
        match self.dice.below(10) {
            0 => Exit::Return,
            1 | 2 if d > 0 => Exit::Leave(self.dice.below(d) as u32),
            3 | 4 if d > 0 => Exit::Again(self.dice.below(d) as u32),
            _ => Exit::Fall,
        }
    }

    fn action(&mut self, st: &mut Live, depth: usize, exit: Exit) -> Option<Block> {
        let free = self.spare(st, exit);
        let int = |n| cint(n, IntTy::U8);
        match self.dice.below(26) {
            0 | 1 => {
                let first = self.dice.chance(50);
                let (x, ready) = if first { (self.a, free.a) } else { (self.b, free.b) };
                if !self.allow(ready) { return None }
                if first { st.a = false } else { st.b = false }
                Some(vec![drop_(pl(x))])
            }
            2 | 3 => {
                let i = self.dice.below(2);
                if !self.allow([free.l, free.r][i]) { return None }
                if i == 0 { st.l = false } else { st.r = false }
                Some(vec![drop_(self.half(i))])
            }
            4 => {
                if !self.allow(free.l && free.r) { return None }
                (st.l, st.r) = (false, false);
                Some(vec![drop_(pl(self.q))])
            }
            5 => {
                if !self.allow(st.o) { return None }
                st.o = false;
                Some(vec![drop_(pl(self.o))])
            }
            6 => {
                let ab = self.dice.chance(50);
                let ready = if ab { free.b && !st.a } else { free.a && !st.b };
                if !self.allow(ready) { return None }
                (st.a, st.b) = (ab, !ab);
                let (to, from) = if ab { (self.a, self.b) } else { (self.b, self.a) };
                Some(vec![assign(pl(to), mov(from))])
            }
            7 | 8 => {
                // Fill the missing half.
                let i = self.dice.below(2);
                let (gone, other) = if i == 0 { (!st.l, st.r) } else { (!st.r, st.l) };
                let use_a = self.dice.chance(50);
                let ready = gone && other && if use_a { free.a } else { free.b };
                if !self.allow(ready) { return None }
                if i == 0 { st.l = true } else { st.r = true }
                let x = if use_a { st.a = false; self.a } else { st.b = false; self.b };
                Some(vec![assign(self.half(i), mov(x))])
            }
            9 => {
                // Exchange a half with a box, which a loop may repeat.
                let i = self.dice.below(2);
                let whole = st.l && st.r;
                if !self.allow(whole && st.a) { return None }
                Some(vec![drop_(self.half(i)), assign(self.half(i), mov(self.a)), self.renew(st)?])
            }
            10 => {
                if !self.allow(!st.o && free.a) { return None }
                (st.o, st.a) = (true, false);
                let t = self.f.temp(maybe(cell()));
                Some(vec![let_(t, Rvalue::Some(mov(self.a))), assign(pl(self.o), mov(t))])
            }
            11 => {
                if !self.allow(!st.o) { return None }
                st.o = true;
                let t = self.f.temp(maybe(cell()));
                Some(vec![let_(t, Rvalue::None), assign(pl(self.o), mov(t))])
            }
            12 => {
                if !self.allow(!st.l && !st.r && free.a && free.b) { return None }
                *st = Live { a: false, b: false, l: true, r: true, ..*st };
                let t = self.f.temp(Ty::Struct(self.pair));
                let fields = vec![mov(self.a), mov(self.b)];
                Some(vec![let_(t, Rvalue::Struct { ty: self.pair, fields }), assign(pl(self.q), mov(t))])
            }
            13 => {
                if !self.allow(!st.e) { return None }
                let k = if free.b { 1 } else { 0 };
                st.e = true;
                let t = self.f.temp(Ty::Enum(self.parcel));
                let fields = if k == 1 { st.b = false; vec![mov(self.b)] } else { vec![] };
                Some(vec![let_(t, variant(self.parcel, k, fields)), assign(pl(self.e), mov(t))])
            }
            14 => {
                // Read or write through a box.
                let at = match self.dice.below(3) {
                    0 => self.allow(st.a).then(|| pl_deref(pl(self.a))),
                    1 => self.allow(st.l).then(|| pl_deref(self.half(0))),
                    _ => self.allow(st.r).then(|| pl_deref(self.half(1))),
                }?;
                Some(if self.dice.chance(50) { vec![assign(at, int(7))] } else { self.read(at) })
            }
            15 => {
                // A box in a checked variant.
                let (root, k) = if self.dice.chance(50) { (self.o, 1) } else { (self.e, 1 + self.dice.below(2) as u32) };
                let live = if root == self.o { st.o } else { st.e };
                if !self.allow(live && exit == Exit::Return) { return None }
                let at = pl_payload(pl(root), k, 0);
                let mut out = if self.slips() { vec![] } else { vec![variant_check(pl(root), k)] };
                if free.a && self.dice.chance(60) {
                    st.a = false;
                    out.extend([drop_(at.clone()), assign(at.clone(), mov(self.a))]);
                }
                out.extend(self.read(pl_deref(at)));
                Some(out)
            }
            16 => {
                // An element of the array of boxes is emptied and filled again.
                let k = self.dice.below(2);
                let (d, r) = (self.boxes[k], self.boxes[if self.slips() { 1 - k } else { k }]);
                let t = self.f.temp(maybe(cell()));
                let mut out = vec![drop_(pl_index(pl(self.w), d)), let_(t, Rvalue::None)];
                if self.dice.chance(30) {
                    let k3 = self.f.temp(size());
                    out.push(bounds_check(k3, copy(self.raw[k]), pl(self.z)));
                    out.extend(self.read_option(pl_index(pl(self.z), k3)));
                }
                out.push(assign(pl_index(pl(self.w), r), mov(t)));
                Some(out)
            }
            17 | 18 => {
                // A fact about an element, and perhaps a write to an element.
                let [k, j] = [self.dice.below(2), self.dice.below(2)].map(|x| self.checked[x]);
                let at = pl_index(pl(self.z), k);
                let mut out = vec![variant_check(at.clone(), 1)];
                if self.dice.chance(self.slip * 4) {
                    let t = self.f.temp(maybe(byte()));
                    out.extend([let_(t, Rvalue::None), assign(pl_index(pl(self.z), j), copy(t))]);
                }
                out.extend(self.read(pl_payload(at.clone(), 1, 0)));
                if self.dice.chance(30) {
                    let t = self.f.temp(maybe(byte()));
                    out.extend([let_(t, Rvalue::Some(int(3))), assign(at, copy(t))]);
                }
                Some(out)
            }
            19 | 20 if depth > 0 => {
                let cond = self.condition();
                let before = *st;
                let ending = self.ending();
                let turn = self.dice.chance(50);
                let mut paths = vec![];
                for x in if turn { [Exit::Fall, ending] } else { [ending, Exit::Fall] } {
                    let mut s = before;
                    let code = self.block(&mut s, depth - 1, x, false);
                    paths.push((s, code, x));
                }
                let mut sides = self.join(st, &before, paths).into_iter();
                let mut out = cond.0;
                out.push(if_(cond.1, sides.next()?, sides.next()?));
                Some(out)
            }
            21 | 22 if depth > 0 => {
                // Take an option or an enum apart.
                let option = self.dice.chance(50);
                if !self.allow(if option { st.o } else { st.e }) { return None }
                if option { st.o = false } else { st.e = false }
                let before = *st;
                let (root, sizes) = if option { (self.o, vec![0, 1]) } else { (self.e, vec![0, 1, 2]) };
                let mut order = sizes;
                if self.dice.chance(50) { order.reverse() }
                let wild = self.dice.chance(25);
                let last = order.len() - 1;
                let mut pats = vec![];
                let mut paths = vec![];
                for (i, k) in order.into_iter().enumerate() {
                    let mut s = before;
                    let mut code = vec![];
                    let pat = if wild && i == last {
                        Pattern::Wildcard
                    } else {
                        let mut binds = vec![];
                        for part in 0..k {
                            if part == 1 {
                                binds.push(None);
                            }
                            if self.dice.chance(70) {
                                let x = self.f.temp(cell());
                                code.extend(self.place(&mut s, x));
                                binds.push(Some(x));
                            } else {
                                binds.push(None);
                            }
                        }
                        if option && k == 0 { Pattern::None } else { bind(k as u32, binds) }
                    };
                    let x = if i == 0 { Exit::Fall } else { self.ending() };
                    code.extend(self.block(&mut s, depth - 1, x, false));
                    pats.push(pat);
                    paths.push((s, code, x));
                }
                let bodies = self.join(st, &before, paths);
                Some(vec![switch(mov(root), pats.into_iter().zip(bodies).collect())])
            }
            23 | 24 if depth > 0 && self.heads.len() < 2 => {
                // A counted loop.
                let left = self.f.local_mut("left", byte());
                let more = self.f.temp(Ty::Bool);
                let less = self.f.temp(byte());
                let times = 1 + self.dice.below(3) as i128;
                let head = *st;
                self.heads.push(head);
                let mut s = head;
                let mut test = vec![let_(more, bin(BinOp::Gt, copy(left), int(0)))];
                if self.dice.chance(15) {
                    test.extend(self.action(&mut s, 0, Exit::Fall).unwrap_or_default());
                    test.extend(self.settle(&mut s, head));
                }
                let mut body = vec![let_(less, bin(BinOp::SubWrap, copy(left), int(1))), assign(pl(left), copy(less))];
                body.extend(self.block(&mut s, depth - 1, Exit::Fall, false));
                body.extend(self.settle(&mut s, head));
                self.heads.pop();
                *st = head;
                Some(vec![let_(left, use_(int(times))), while_(test, copy(more), vec![], vec![], body)])
            }
            25 if self.slips() => {
                // One side of a branch forgets to agree.
                let c = self.flags[self.dice.below(3)];
                let x = if self.dice.chance(50) { drop_(self.half(0)) } else { drop_(pl(self.a)) };
                Some(vec![if_(copy(c), vec![x], vec![])])
            }
            _ => None,
        }
    }

    /// A fresh box for `a`, taken from the pair.
    fn renew(&mut self, st: &mut Live) -> Option<Stmt> {
        if !st.b || self.heads.last().is_some_and(|h| h.b) && !self.slips() {
            st.a = false;
            return (self.heads.is_empty()).then(|| assign(pl(self.n), cint(1, IntTy::U8)));
        }
        st.b = false;
        Some(assign(pl(self.a), mov(self.b)))
    }

    fn read(&mut self, at: Place) -> Block {
        let t = self.f.temp(byte());
        vec![let_(t, Rvalue::Load(at)), assign(pl(self.n), copy(t))]
    }

    fn read_option(&mut self, at: Place) -> Block {
        let mut out = vec![variant_check(at.clone(), 1)];
        out.extend(self.read(pl_payload(at, 1, 0)));
        out
    }

    fn condition(&mut self) -> (Block, Operand) {
        if self.dice.chance(70) {
            return (vec![], copy(self.flags[self.dice.below(3)]));
        }
        let t = self.f.temp(Ty::Bool);
        (vec![let_(t, bin(BinOp::Eq, copy(self.n), cint(0, IntTy::U8)))], copy(t))
    }
}

/// One named function in a batch of its own.
fn single(folder: &Path, name: &str, types: fn() -> ProgramBuilder, rows: Vec<Vec<Value>>, f: Func) {
    let mut batch = Batch::new(folder, &format!("case_{name}"), types, rows);
    batch.add(f);
    batch.write();
}

fn act(ret: Ty) -> FnBuilder {
    let mut f = FnBuilder::new(M, "act", ret);
    f.without_termination().public();
    f
}

/// Two checked indices of one array, equal in the second row.
fn aliases(folder: &Path) {
    let v = ParamMode::Value;
    let plain = || maybe(byte());
    let pairs = |a: Value| vec![vec![a.clone(), at(0), at(1)], vec![a, at(1), at(1)]];
    let bytes = || pairs(Value::Array(vec![some(u(10)), some(u(11))]));
    let cells = || pairs(Value::Array(vec![some(held(10)), some(held(11))]));
    // The array in a mutable local, its two indices, and a check at the first.
    let open = |f: &mut FnBuilder, t: Ty, same: bool| {
        let (a, i, j) = (f.param("a", two(t.clone()), v), f.param("i", size(), v), f.param("j", size(), v));
        let l = f.local_mut("l", two(t.clone()));
        let (x, y) = (f.temp(size()), f.temp(size()));
        let from = if t == maybe(byte()) { copy(a) } else { mov(a) };
        let code = vec![
            let_(l, use_(from)),
            bounds_check(x, copy(i), pl(l)),
            bounds_check(y, copy(j), pl(l)),
            variant_check(pl_index(pl(l), x), 1),
        ];
        (l, x, if same { x } else { y }, code)
    };
    for (name, same) in [("alias_read", false), ("alias_same", true)] {
        let mut f = act(byte());
        let (l, x, y, mut code) = open(&mut f, plain(), same);
        let (n, r) = (f.temp(plain()), f.temp(byte()));
        code.extend([
            let_(n, Rvalue::None),
            assign(pl_index(pl(l), y), copy(n)),
            let_(r, Rvalue::Load(pl_payload(pl_index(pl(l), x), 1, 0))),
            ret(copy(r)),
        ]);
        single(folder, name, types, bytes(), f.finish(code));
    }
    let mut f = act(two(plain()));
    let (l, x, y, mut code) = open(&mut f, plain(), false);
    let n = f.temp(plain());
    code.extend([
        let_(n, Rvalue::None),
        assign(pl_index(pl(l), y), copy(n)),
        assign(pl_payload(pl_index(pl(l), x), 1, 0), cint(9, IntTy::U8)),
        ret(copy(l)),
    ]);
    single(folder, "alias_write", types, bytes(), f.finish(code));
    // The box under the check is freed through the other index, then read.
    let mut f = act(byte());
    let (l, x, y, mut code) = open(&mut f, maybe(cell()), false);
    let (n, r) = (f.temp(maybe(cell())), f.temp(byte()));
    code.extend([
        drop_(pl_index(pl(l), y)),
        let_(n, Rvalue::None),
        assign(pl_index(pl(l), y), mov(n)),
        let_(r, Rvalue::Load(pl_deref(pl_payload(pl_index(pl(l), x), 1, 0)))),
        drop_(pl(l)),
        ret(copy(r)),
    ]);
    single(folder, "alias_box", types, cells(), f.finish(code));
    // A write below an element that was dropped through the other index.
    let mut f = act(two(cell()));
    let (a, b) = (f.param("a", two(cell()), v), f.param("b", cell(), v));
    let (i, j) = (f.param("i", size(), v), f.param("j", size(), v));
    let l = f.local_mut("l", two(cell()));
    let (x, y) = (f.temp(size()), f.temp(size()));
    let code = vec![
        let_(l, use_(mov(a))),
        bounds_check(x, copy(i), pl(l)),
        bounds_check(y, copy(j), pl(l)),
        drop_(pl_index(pl(l), x)),
        assign(pl_deref(pl_index(pl(l), y)), cint(77, IntTy::U8)),
        assign(pl_index(pl(l), x), mov(b)),
        ret(mov(l)),
    ];
    let start = Value::Array(vec![held(10), held(11)]);
    let rows = [0, 1].map(|j| vec![start.clone(), held(12), at(0), at(j)]).into();
    single(folder, "alias_dropped", types, rows, f.finish(code));
    // Writes that leave the checked tag alone, whichever element they reach.
    let mut f = act(byte());
    let (l, x, y, mut code) = open(&mut f, plain(), false);
    let r = f.temp(byte());
    code.extend([
        variant_check(pl_index(pl(l), y), 1),
        assign(pl_payload(pl_index(pl(l), y), 1, 0), cint(9, IntTy::U8)),
        let_(r, Rvalue::Load(pl_payload(pl_index(pl(l), x), 1, 0))),
        ret(copy(r)),
    ]);
    single(folder, "alias_deeper", types, bytes(), f.finish(code));
    let row = Ty::Struct(TypeId(0));
    let mut f = act(byte());
    let (a, i, j) = (f.param("a", two(row.clone()), v), f.param("i", size(), v), f.param("j", size(), v));
    let l = f.local_mut("l", two(row));
    let (x, y, n, r) = (f.temp(size()), f.temp(size()), f.temp(plain()), f.temp(byte()));
    let part = |k, field| {
        let mut q = pl_index(pl(l), k);
        q.proj.push(Proj::Field(field));
        q
    };
    let code = vec![
        let_(l, use_(copy(a))),
        bounds_check(x, copy(i), pl(l)),
        bounds_check(y, copy(j), pl(l)),
        variant_check(part(x, 0), 1),
        let_(n, Rvalue::None),
        assign(part(y, 1), copy(n)),
        let_(r, Rvalue::Load(pl_payload(part(x, 0), 1, 0))),
        ret(copy(r)),
    ];
    let row = |n| Value::Struct(TypeId(0), vec![some(u(n)), some(u(n + 1))]);
    single(folder, "alias_fields", options, pairs(Value::Array(vec![row(10), row(20)])), f.finish(code));
}

fn options() -> ProgramBuilder {
    let mut b = ProgramBuilder::new("static");
    let fields = [("a", maybe(byte())), ("b", maybe(byte()))];
    assert_eq!(b.add_struct(M, "Row", &fields, true), TypeId(0));
    b
}

fn list() -> ProgramBuilder {
    let mut b = ProgramBuilder::new("static");
    let me = Ty::Struct(TypeId(0));
    assert_eq!(b.add_struct(M, "List", &[("next", maybe(owner(me)))], false), TypeId(0));
    b
}

/// Rules outside ownership on which the two checkers differ.
fn elsewhere(folder: &Path) {
    let v = ParamMode::Value;
    let end = Value::Struct(TypeId(0), vec![none()]);
    let mut f = act(Ty::Unit);
    let x = f.param("x", Ty::Struct(TypeId(0)), v);
    single(folder, "recursive_type", list, vec![vec![end]], f.finish(vec![drop_(pl(x)), ret_unit()]));
    let mut f = act(byte());
    let x = f.param("x", byte(), v);
    let r = f.temp(byte());
    let code = vec![let_(r, use_(copy(x))), let_(r, use_(cint(4, IntTy::U8))), ret(copy(r))];
    single(folder, "second_let", types, vec![vec![u(3)]], f.finish(code));
    let mut f = FnBuilder::new(M, "act", Ty::Unit);
    f.public();
    let c = f.param("c", Ty::Bool, v);
    let code = vec![while_(vec![], copy(c), vec![], vec![], vec![]), ret_unit()];
    single(folder, "no_measure", types, vec![vec![Value::Bool(false)], vec![Value::Bool(true)]], f.finish(code));
}

/// Small named cases of the rules that the generator exercises.
fn named(folder: &Path) {
    let v = ParamMode::Value;
    let pair = || Value::Struct(PAIR, vec![held(20), held(21)]);
    let flags = || [false, true].map(|c| vec![pair(), held(22), Value::Bool(c)]).to_vec();
    let half = |q, i| pl_field(q, &[i]);
    type Body = fn(LocalId, LocalId, LocalId, &dyn Fn(LocalId, u32) -> Place) -> Block;
    let cases: [(&str, Body); 11] = [
        ("join_agree", |q, x, c, half| vec![
            if_(copy(c), vec![drop_(half(q, 0)), drop_(pl(x))], vec![drop_(pl(x)), drop_(half(q, 0))]),
            drop_(half(q, 1)),
        ]),
        ("join_split", |q, x, c, _| vec![if_(copy(c), vec![drop_(pl(x))], vec![]), drop_(pl(q)), drop_(pl(x))]),
        ("hole_split", |q, x, c, half| vec![
            if_(copy(c), vec![drop_(half(q, 0))], vec![drop_(half(q, 1))]),
            drop_(pl(x)), drop_(half(q, 0)), drop_(half(q, 1)),
        ]),
        ("hole_filled", |q, x, c, half| vec![
            if_(copy(c), vec![drop_(half(q, 0)), assign(half(q, 0), mov(x))], vec![drop_(pl(x))]),
            drop_(pl(q)),
        ]),
        ("hole_maybe_filled", |q, x, c, half| vec![
            if_(copy(c), vec![drop_(half(q, 0))], vec![]),
            assign(half(q, 0), mov(x)), drop_(pl(q)),
        ]),
        ("hole_other", |q, x, c, half| vec![
            if_(copy(c), vec![], vec![drop_(half(q, 0))]),
            drop_(pl(x)), drop_(pl(q)),
        ]),
        ("last_half", |q, x, c, half| vec![
            drop_(half(q, 1)),
            if_(copy(c), vec![drop_(half(q, 0)), drop_(pl(x))], vec![drop_(half(q, 0)), drop_(pl(x))]),
        ]),
        ("loop_again", |q, x, c, _| vec![
            while_(vec![], copy(c), vec![], vec![], vec![drop_(pl(x))]),
            drop_(pl(x)), drop_(pl(q)),
        ]),
        ("loop_consumes", |q, x, c, _| vec![
            while_(vec![], copy(c), vec![], vec![], vec![drop_(pl(x)), break_(0)]),
            drop_(pl(q)),
        ]),
        ("loop_returns", |q, x, c, _| vec![
            while_(vec![], copy(c), vec![], vec![], vec![drop_(pl(x)), drop_(pl(q)), ret_unit()]),
            drop_(pl(x)), drop_(pl(q)),
        ]),
        ("loop_leaks", |q, x, c, _| vec![
            while_(vec![], copy(c), vec![], vec![], vec![drop_(pl(x)), ret_unit()]),
            drop_(pl(x)), drop_(pl(q)),
        ]),
    ];
    for (name, body) in cases {
        let mut f = act(Ty::Unit);
        let p = f.param("p", Ty::Struct(PAIR), v);
        let y = f.param("y", cell(), v);
        let c = f.param("c", Ty::Bool, v);
        let (q, x) = (f.local_mut("q", Ty::Struct(PAIR)), f.local_mut("x", cell()));
        let mut code = vec![let_(q, use_(mov(p))), let_(x, use_(mov(y)))];
        code.extend(body(q, x, c, &half));
        code.push(ret_unit());
        single(folder, name, types, flags(), f.finish(code));
    }
}

/// Assertions between the statements. The interpreter and the machine step over
/// them, and the two checkers must keep what they know.
fn assertive(b: &mut Block, n: &mut usize) {
    for mut s in std::mem::take(b) {
        *n += 1;
        if *n % 4 == 1 {
            b.push(assert_(s_bool(true)));
        }
        match &mut s.kind {
            StmtKind::If { then_block, else_block, .. } => {
                assertive(then_block, n);
                assertive(else_block, n);
            }
            StmtKind::While { head, body, .. } => {
                assertive(head, n);
                assertive(body, n);
            }
            StmtKind::Switch { arms, .. } => arms.iter_mut().for_each(|a| assertive(&mut a.body, n)),
            _ => {}
        }
        b.push(s);
    }
}

fn mixed(folder: &Path, dice: &mut Dice) {
    for k in 0..288 {
        let mut batch = Batch::new(folder, &format!("mix_{k:03}"), types, rows());
        for i in 0..4 {
            let mut f = generate(&format!("f{i}"), dice, [0, 1, 2, 4][k % 4]);
            if k % 8 > 3 {
                let body = f.body.as_mut().unwrap();
                assertive(body, &mut 0);
                number_sites(body);
            }
            batch.add(f);
        }
        batch.write();
    }
}

fn main() {
    let args = env::args_os().nth(1).unwrap();
    let folder = Path::new(&args);
    let mut dice = Dice(20_261_223);
    aliases(folder);
    elsewhere(folder);
    named(folder);
    // A second argument leaves only the directed programs.
    if env::args().nth(2).is_none() {
        mixed(folder, &mut dice);
    }
}
