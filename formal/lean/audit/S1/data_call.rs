//! Programs with calls through the real validator and interpreter.
//! Run in a disposable source tree. A seeded generator writes a group of
//! functions that call each other, tracks which boxes are live, and sometimes
//! ignores what it knows. The validator judges the group, and each function
//! beside bare signatures. Accepted and refused groups go to separate batches.
use makoto_core::*;
use makoto_interp::{Error, Interpreter, Limits, Outcome, ResourceLimit, Value};
use makoto_validate::build::*;
use serde_json::{Value as Json, json};
use std::{collections::{BTreeMap, BTreeSet}, env, fs, path::Path, sync::OnceLock};

pub const M: &str = "main";
pub const PAIR: TypeId = TypeId(0);
pub const PARCEL: TypeId = TypeId(1);
pub const STEPS: u64 = 3000;
/// Callees from here on are the operations of the next list. A program gets the
/// records of those that it uses, by name and after all its functions.
pub const KIT: u32 = 100_000;
pub static OPERATIONS: OnceLock<Vec<Func>> = OnceLock::new();

pub fn owner(t: Ty) -> Ty {
    Ty::Box(Box::new(t))
}
pub fn maybe(t: Ty) -> Ty {
    Ty::Option(Box::new(t))
}
pub fn two(t: Ty) -> Ty {
    Ty::Array(Box::new(t), 2)
}
pub fn byte() -> Ty {
    Ty::Int(IntTy::U8)
}
pub fn cell() -> Ty {
    owner(byte())
}
pub fn u(n: i128) -> Value {
    Value::int(n, IntTy::U8)
}
pub fn at(n: i128) -> Value {
    Value::int(n, IntTy::Usize)
}
pub fn held(n: i128) -> Value {
    Value::Box(Box::new(u(n)))
}
pub fn some(v: Value) -> Value {
    Value::Option(Some(Box::new(v)))
}
pub fn none() -> Value {
    Value::Option(None)
}
pub fn int(n: i128) -> Operand {
    cint(n, IntTy::U8)
}

pub fn show(v: &Value) -> Json {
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
        Value::Vec(xs, cap) => json!([9, cap, all(xs)]),
        other => panic!("outside the experiment: {other:?}"),
    }
}

/// The codes of a refusal, or the outcome of every row.
pub fn judge(p: &Program, f: FnId, depth: u32, rows: &[Vec<Value>]) -> Result<Vec<Json>, BTreeSet<String>> {
    let vm = match Interpreter::new(p) {
        Ok(vm) => vm.with_limits(Limits { max_steps: STEPS, max_call_depth: depth, ..Limits::default() }),
        Err(Error::IllFormed(ds)) => {
            if env::var_os("DEBUG").is_some() {
                ds.iter().for_each(|d| eprintln!("{} {}", d.code, d.message));
            }
            return Err(ds.iter().map(|d| d.code.to_string()).collect());
        }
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
                Outcome::Returned(v) => {
                    // The final values of the exclusive parameters, if there are any.
                    let refs: Vec<Json> = run.referents.iter().flatten().map(show).collect();
                    if refs.is_empty() { json!(["return", show(v), run.steps]) } else { json!(["return", show(v), run.steps, refs]) }
                }
                Outcome::Fault(x) => json!([x.class.name(), x.site.0, run.steps]),
                Outcome::ResourceLimit(ResourceLimit::Steps(_)) => json!(["limit", 0, run.steps]),
                Outcome::ResourceLimit(ResourceLimit::CallDepth(_)) => json!(["depth", 0, run.steps]),
                Outcome::Inconclusive(why) => json!(["internal", why, 0]),
                other => panic!("{other:?}"),
            }
        }
    };
    Ok(rows.iter().map(one).collect())
}

fn callees(code: &mut Block, k: &mut dyn FnMut(&mut u32)) {
    for s in code {
        match &mut s.kind {
            StmtKind::Call { callee: Callee::Fn(f), .. } => k(&mut f.0),
            StmtKind::If { then_block, else_block, .. } => {
                callees(then_block, k);
                callees(else_block, k);
            }
            StmtKind::Switch { arms, .. } => arms.iter_mut().for_each(|a| callees(&mut a.body, k)),
            StmtKind::While { head, body, .. } => {
                callees(head, k);
                callees(body, k);
            }
            _ => {}
        }
    }
}

/// Functions that call each other. The first one is called from outside.
pub struct Group {
    pub fns: Vec<Func>,
    pub depth: u32,
    pub rows: Vec<Vec<Value>>,
}

pub fn program(types: fn() -> ProgramBuilder, groups: &[&Group]) -> (Program, Vec<u32>) {
    let mut b = types();
    // Builtins come first.
    let mut n = b.program().fns.len() as u32;
    let (mut starts, mut all) = (vec![], vec![]);
    for g in groups {
        starts.push(n);
        for f in &g.fns {
            let mut f = f.clone();
            callees(f.body.as_mut().unwrap(), &mut |i| *i += if *i < KIT { n } else { 0 });
            f.name.name = format!("{}_{n}", f.name.name);
            all.push(f);
        }
        n += g.fns.len() as u32;
    }
    let record = |i: u32| &OPERATIONS.get().unwrap()[(i - KIT) as usize];
    let mut used = BTreeMap::new();
    for f in &mut all {
        callees(f.body.as_mut().unwrap(), &mut |i| if *i >= KIT { used.insert(record(*i).name.to_string(), *i); });
    }
    let places: BTreeMap<u32, u32> = used.values().zip(n..).map(|(i, k)| (*i, k)).collect();
    for mut f in all {
        callees(f.body.as_mut().unwrap(), &mut |i| *i = *places.get(i).unwrap_or(i));
        b.add_fn(f);
    }
    for i in used.values() {
        b.add_fn(record(*i).clone());
    }
    (b.finish(), starts)
}

/// Groups that share their types.
pub struct Batch<'a> {
    folder: &'a Path,
    name: String,
    types: fn() -> ProgramBuilder,
    accepted: Vec<(Group, Json, Json)>,
    refused: Vec<(Group, Json, Json)>,
}

impl<'a> Batch<'a> {
    pub fn new(folder: &'a Path, name: &str, types: fn() -> ProgramBuilder) -> Self {
        Batch { folder, name: name.into(), types, accepted: vec![], refused: vec![] }
    }

    pub fn add(&mut self, g: Group) {
        let judge = |g: &Group, rows: &[Vec<Value>]| {
            let (p, starts) = program(self.types, &[g]);
            judge(&p, FnId(starts[0]), g.depth, rows)
        };
        let whole = judge(&g, &g.rows);
        // One function, while the others keep only their signatures.
        let parts: Vec<Json> = (0..g.fns.len())
            .map(|k| {
                let mut alone = Group { fns: g.fns.clone(), depth: g.depth, rows: vec![] };
                for (i, f) in alone.fns.iter_mut().enumerate() {
                    if i != k {
                        f.body = Some(vec![unreachable()]);
                    }
                }
                match judge(&alone, &[]) {
                    Ok(_) => json!([]),
                    Err(codes) => json!(codes),
                }
            })
            .collect();
        match whole {
            Ok(runs) => self.accepted.push((g, json!(parts), json!(runs))),
            Err(codes) => self.refused.push((g, json!(parts), json!(codes))),
        }
    }

    pub fn write(&self) {
        for (side, list) in [("accepted", &self.accepted), ("refused", &self.refused)] {
            if list.is_empty() {
                continue;
            }
            let (p, starts) = program(self.types, &list.iter().map(|x| &x.0).collect::<Vec<_>>());
            // Together the groups get the same verdict as alone.
            assert_eq!(Interpreter::new(&p).is_ok(), side == "accepted", "{}", self.name);
            let all: Vec<Json> = list
                .iter()
                .zip(starts)
                .map(|((g, parts, seen), n)| {
                    let rows: Vec<Vec<Json>> = g.rows.iter().map(|r| r.iter().map(show).collect()).collect();
                    json!([n, g.depth, parts, rows, seen])
                })
                .collect();
            let put = |ext: &str, x: &Json| {
                let path = self.folder.join(format!("{}.{side}.{ext}", self.name));
                fs::write(path, serde_json::to_vec(x).unwrap()).unwrap();
            };
            put("json", &serde_json::to_value(&p).unwrap());
            put("seen", &json!(all));
        }
    }
}

pub struct Dice(pub u64);

impl Dice {
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    pub fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    pub fn chance(&mut self, percent: u64) -> bool {
        self.next() % 100 < percent
    }
    pub fn one<T: Copy>(&mut self, xs: &[T]) -> T {
        xs[self.below(xs.len())]
    }
}

/// The types of the experiment.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum K {
    Byte,
    Flag,
    Size,
    /// Two optional bytes.
    Row,
    Cell,
    Opt,
    Pair,
    Parcel,
    /// Two optional boxes.
    Cells,
}
pub use K::*;

pub const OWNERS: [K; 5] = [Cell, Opt, Pair, Parcel, Cells];

impl K {
    pub fn ty(self) -> Ty {
        match self {
            Byte => byte(),
            Flag => Ty::Bool,
            Size => Ty::Int(IntTy::Usize),
            Row => two(maybe(byte())),
            Cell => cell(),
            Opt => maybe(cell()),
            Pair => Ty::Struct(PAIR),
            Parcel => Ty::Enum(PARCEL),
            Cells => two(maybe(cell())),
        }
    }
    pub fn plain(self) -> bool {
        !OWNERS.contains(&self)
    }
    /// A value for row `r` whose boxes start at `n`.
    pub fn value(self, r: usize, n: i128) -> Value {
        let opt = |on: bool, n| if on { some(held(n)) } else { none() };
        match self {
            Byte => u((r % 6) as i128),
            Flag => Value::Bool(r % 2 == 1),
            Size => at((r / 2 % 2) as i128),
            Row => Value::Array(vec![some(u(n)), if r % 4 == 3 { none() } else { some(u(n + 1)) }]),
            Cell => held(n),
            Opt => opt(r % 3 != 2, n),
            Pair => Value::Struct(PAIR, vec![held(n), held(n + 1)]),
            Parcel => match (r + n as usize) % 3 {
                0 => Value::variant(PARCEL, 2, vec![held(n), u(5), held(n + 1)]),
                1 => Value::variant(PARCEL, 1, vec![held(n)]),
                _ => Value::variant(PARCEL, 0, vec![]),
            },
            Cells => Value::Array(vec![some(held(n)), opt(r % 4 != 3, n + 1)]),
        }
    }
}

pub fn types() -> ProgramBuilder {
    let mut b = ProgramBuilder::new("calls");
    let s = b.add_struct(M, "Pair", &[("l", cell()), ("r", cell())], false);
    let e = b.add_payload_enum(M, "Parcel", &[("Zero", vec![]), ("One", vec![cell()]), ("Two", vec![cell(), byte(), cell()])]);
    assert_eq!((s, e), (PAIR, PARCEL));
    b
}

/// The arguments that the calls of a family may use.
#[derive(Clone, Copy, PartialEq)]
pub enum Family {
    Values,
    Roots,
    Places,
}

#[derive(Clone)]
pub struct Sig {
    params: Vec<(K, ParamMode)>,
    ret: Option<K>,
}

pub fn signature(dice: &mut Dice, family: Family, main: bool) -> Sig {
    let v = ParamMode::Value;
    // The first parameter bounds the depth of a recursion.
    let mut params = vec![(Byte, v)];
    if main {
        params.extend([(Flag, v), (Flag, v), (Size, v), (dice.one(&OWNERS), v), (dice.one(&OWNERS), v)]);
    }
    if family == Family::Places {
        // Arrays and pairs to lend parts of, and callees with several loans.
        if main {
            params.extend([(Cells, v), (Pair, v)]);
        } else {
            for _ in 0..1 + dice.below(3) {
                params.push((dice.one(&[Opt, Opt, Opt, Cell, Cell, Byte, Cells, Pair]), dice.one(&[ParamMode::Ref, ParamMode::RefMut, ParamMode::RefMut])));
            }
        }
    }
    for _ in 0..1 + dice.below(3) {
        let k = if dice.chance(75) { dice.one(&OWNERS) } else { dice.one(&[Byte, Flag, Size, Row]) };
        let mode = if main || family == Family::Values { v } else { dice.one(&[v, v, ParamMode::Ref, ParamMode::RefMut, ParamMode::RefMut]) };
        params.push((k, mode));
    }
    let ret = if dice.chance(20) { None } else { Some(dice.one(&[Byte, Flag, Size, Row, Cell, Cell, Opt, Opt, Pair, Parcel, Cells])) };
    // A box can only come from an argument.
    let boxes = |params: &[(K, ParamMode)]| params.iter().filter(|x| **x == (Cell, v)).count();
    let want = match ret {
        Some(Cell) => 1,
        Some(Pair) if !params.contains(&(Pair, v)) => 2,
        _ => 0,
    };
    while boxes(&params) < want {
        params.push((Cell, v));
    }
    Sig { params, ret }
}

#[derive(Clone, Copy)]
pub struct Var {
    id: LocalId,
    k: K,
    mode: Option<ParamMode>,
    mutable: bool,
    /// Kept for the result.
    kept: bool,
}

/// Which parts of each variable are live. Only a pair has two parts.
type State = Vec<[bool; 2]>;
pub const FULL: [bool; 2] = [true, true];
pub const GONE: [bool; 2] = [false, false];

#[derive(Clone, Copy, PartialEq)]
pub enum Exit {
    Fall,
    Leave(u32),
    Again(u32),
    Return,
}

pub struct Gen<'d> {
    f: FnBuilder,
    dice: &'d mut Dice,
    family: Family,
    /// Percentage of decisions that ignore the tracked state.
    slip: u64,
    sigs: &'d [Sig],
    me: usize,
    vars: Vec<Var>,
    /// How often each variable was changed.
    turns: Vec<u32>,
    /// State at each enclosing loop head, outermost first.
    heads: Vec<State>,
    /// Roots that the arguments so far lend at all, and lend or move alone.
    lent: Vec<usize>,
    alone: Vec<usize>,
    /// Roots of which only parts are lent, with the last part.
    parts: Vec<(usize, usize)>,
}

pub fn function(dice: &mut Dice, family: Family, slip: u64, sigs: &[Sig], me: usize) -> Func {
    let sig = &sigs[me];
    let mut f = FnBuilder::new(M, &format!("f{me}"), sig.ret.map_or(Ty::Unit, K::ty));
    f.without_termination().public();
    let ids: Vec<LocalId> = sig.params.iter().enumerate().map(|(i, (k, m))| f.param(&format!("p{i}"), k.ty(), *m)).collect();
    let mut g = Gen { f, dice, family, slip, sigs, me, vars: vec![], turns: vec![], heads: vec![], lent: vec![], alone: vec![], parts: vec![] };
    let mut st = State::new();
    for (id, (k, m)) in ids.iter().zip(&sig.params) {
        g.enter(&mut st, *id, *k, Some(*m), *m == ParamMode::RefMut);
    }
    let mut code = vec![];
    for i in 0..ids.len() {
        let x = g.vars[i];
        if x.mode == Some(ParamMode::Value) && g.dice.chance(if x.k.plain() { 40 } else if family == Family::Places { 85 } else { 65 }) {
            let y = g.f.local_mut(&format!("v{i}"), x.k.ty());
            code.push(let_(y, use_(if x.k.plain() { copy(x.id) } else { mov(x.id) })));
            if !x.k.plain() {
                st[i] = GONE;
            }
            g.enter(&mut st, y, x.k, None, true);
        }
    }
    let total = g.f.local_mut("total", byte());
    code.push(let_(total, use_(int(0))));
    g.enter(&mut st, total, Byte, None, true);
    let mut want = match sig.ret {
        Some(Cell) => vec![Cell],
        Some(Pair) if sig.params.contains(&(Pair, ParamMode::Value)) => vec![Pair],
        Some(Pair) => vec![Cell, Cell],
        _ => vec![],
    };
    for i in 0..g.vars.len() {
        let x = g.vars[i];
        if let Some(n) = want.iter().position(|k| *k == x.k && st[i] == FULL && !matches!(x.mode, Some(ParamMode::Ref | ParamMode::RefMut))) {
            want.remove(n);
            g.vars[i].kept = true;
        }
    }
    code.extend(g.block(&mut st, 2, Exit::Return, true));
    g.f.finish(code)
}

impl Gen<'_> {
    fn enter(&mut self, st: &mut State, id: LocalId, k: K, mode: Option<ParamMode>, mutable: bool) -> usize {
        self.vars.push(Var { id, k, mode, mutable, kept: false });
        self.turns.push(0);
        st.push(FULL);
        st.len() - 1
    }

    fn slips(&mut self) -> bool {
        self.dice.chance(self.slip)
    }

    fn owned(&self, i: usize) -> bool {
        !matches!(self.vars[i].mode, Some(ParamMode::Ref | ParamMode::RefMut))
    }

    /// A variable that `good` admits. A slip takes any variable of the kind.
    fn pick(&mut self, k: K, good: impl Fn(&Self, usize) -> bool) -> Option<usize> {
        let same = |g: &Self| (0..g.vars.len()).filter(|i| g.vars[*i].k == k).collect::<Vec<_>>();
        let slip = self.slips();
        let mut all = same(self);
        if !slip {
            all.retain(|i| good(self, *i));
        }
        (!all.is_empty()).then(|| self.dice.one(&all))
    }

    /// Whether `i` may be used up here: nothing later expects it.
    fn spare(&self, i: usize, last: bool) -> bool {
        let looped = self.heads.last().is_some_and(|h| h.get(i).is_some_and(|x| *x != GONE));
        self.owned(i) && (last || !self.vars[i].kept && !looped) && !self.lent.contains(&i)
    }

    /// A value of kind `k`, moved or built from what is live.
    fn make(&mut self, st: &mut State, k: K, last: bool) -> Option<(Block, Operand)> {
        let state = st.clone();
        let best = (0..self.vars.len()).find(|i| last && self.vars[*i].kept && self.vars[*i].k == k && state[*i] == FULL);
        let found = match best {
            Some(i) if !self.slips() => Some(i),
            _ => self.pick(k, |g, i| {
                state[i] == FULL && if k.plain() { !g.alone.contains(&i) } else { g.spare(i, last) }
            }),
        };
        if let Some(i) = found.filter(|_| k == Cell || best.is_some() || self.dice.chance(75)) {
            let x = self.vars[i].id;
            if k.plain() {
                return Some((vec![], copy(x)));
            }
            st[i] = GONE;
            self.turns[i] += 1;
            self.alone.push(i);
            self.lent.push(i);
            return Some((vec![], mov(x)));
        }
        let mut code = vec![];
        // An option or an enum can also be made without a box.
        let cells = (0..self.vars.len()).filter(|i| self.vars[*i].k == Cell && state[*i] == FULL && self.spare(*i, last)).count();
        let rv = match k {
            Byte => return Some((vec![], int(self.dice.below(8) as i128))),
            Size => return Some((vec![], cint(self.dice.below(2) as i128, IntTy::Usize))),
            Flag => return Some((vec![], cbool(self.dice.chance(50)))),
            Cell => return None,
            Opt if cells == 0 || self.dice.chance(40) => Rvalue::None,
            Opt => Rvalue::Some(self.parts(st, &[Cell], last, &mut code)?.remove(0)),
            Pair => Rvalue::Struct { ty: PAIR, fields: self.parts(st, &[Cell, Cell], last, &mut code)? },
            Parcel => {
                let n = self.dice.below(1 + cells.min(2));
                let kinds: [&[K]; 3] = [&[], &[Cell], &[Cell, Byte, Cell]];
                variant(PARCEL, n as u32, self.parts(st, kinds[n], last, &mut code)?)
            }
            Row => {
                let mut xs = self.parts(st, &[Byte, Byte], last, &mut code)?;
                for x in &mut xs {
                    let t = self.f.temp(maybe(byte()));
                    let on = self.dice.chance(80);
                    let old = std::mem::replace(x, copy(t));
                    code.push(let_(t, if on { Rvalue::Some(old) } else { Rvalue::None }));
                }
                Rvalue::Array(xs)
            }
            Cells => Rvalue::Array(self.parts(st, &[Opt, Opt], last, &mut code)?),
        };
        let t = self.f.temp(k.ty());
        code.push(let_(t, rv));
        Some((code, if k.plain() { copy(t) } else { mov(t) }))
    }

    fn parts(&mut self, st: &mut State, kinds: &[K], last: bool, code: &mut Block) -> Option<Vec<Operand>> {
        let mut xs = vec![];
        for k in kinds {
            let (more, x) = self.make(st, *k, last)?;
            code.extend(more);
            xs.push(x);
        }
        Some(xs)
    }

    /// `make` outside an argument list.
    fn build(&mut self, st: &mut State, k: K, last: bool) -> Option<(Block, Operand)> {
        (self.lent, self.alone) = (vec![], vec![]);
        let made = self.make(st, k, last);
        (self.lent, self.alone) = (vec![], vec![]);
        made
    }

    fn half(&self, i: usize, n: usize) -> Place {
        pl_field(self.vars[i].id, &[n as u32])
    }

    /// Drop what is live outside the target, and refill what is missing.
    fn settle(&mut self, st: &mut State, to: &State) -> Block {
        let mut out = vec![];
        for i in 0..st.len() {
            let (x, now) = (self.vars[i], st[i]);
            let want = to.get(i).copied().unwrap_or(GONE);
            if x.k.plain() || now == want || self.slips() {
                continue;
            }
            self.turns[i] += 1;
            if want == GONE && now == FULL {
                out.push(drop_(pl(x.id)));
                st[i] = GONE;
            } else if x.k == Pair && now != GONE {
                for n in 0..2 {
                    if now[n] && !want[n] {
                        out.push(drop_(self.half(i, n)));
                        st[i][n] = false;
                    } else if !now[n] && want[n] {
                        if let Some((code, v)) = self.build(st, Cell, false) {
                            out.extend(code);
                            out.push(assign(self.half(i, n), v));
                            st[i][n] = true;
                        }
                    }
                }
            } else if want == FULL && (x.mutable || self.slips()) {
                if let Some((code, v)) = self.build(st, x.k, false) {
                    out.extend(code);
                    out.push(assign(pl(x.id), v));
                    st[i] = FULL;
                }
            }
        }
        for i in 0..st.len() {
            st[i] = if self.vars[i].k.plain() { FULL } else { to.get(i).copied().unwrap_or(GONE) };
        }
        out
    }

    /// The state in which every loan is whole and nothing else is left.
    fn closed(&self) -> State {
        self.vars.iter().map(|x| if matches!(x.mode, Some(ParamMode::Ref | ParamMode::RefMut)) { FULL } else { GONE }).collect()
    }

    fn block(&mut self, st: &mut State, depth: usize, exit: Exit, top: bool) -> Block {
        let mut out = vec![];
        let count = if top { 3 + self.dice.below(4) } else { self.dice.below(3) };
        for _ in 0..count {
            for _ in 0..12 {
                let (old, turns) = (st.clone(), self.turns.clone());
                if let Some(code) = self.action(st, depth) {
                    out.extend(code);
                    break;
                }
                *st = old;
                self.vars.truncate(st.len());
                self.turns = turns;
            }
        }
        match exit {
            Exit::Fall => {}
            Exit::Return => out.extend(self.leave(st)),
            Exit::Leave(d) | Exit::Again(d) => {
                let head = self.heads[self.heads.len() - 1 - d as usize].clone();
                out.extend(self.settle(st, &head));
                out.push(if matches!(exit, Exit::Leave(_)) { break_(d) } else { continue_(d) });
            }
        }
        out
    }

    fn leave(&mut self, st: &mut State) -> Block {
        let heads = std::mem::take(&mut self.heads);
        let mut out = vec![];
        // Loans are refilled first, while boxes are left.
        let mut whole = st.clone();
        for (i, x) in self.vars.iter().enumerate() {
            if x.mode == Some(ParamMode::RefMut) {
                whole[i] = FULL;
            }
        }
        out.extend(self.settle(st, &whole));
        let made = self.sigs[self.me].ret.map(|k| (k, self.build(st, k, true)));
        match made {
            Some((k, Some((code, x)))) => {
                out.extend(code);
                let t = self.f.temp(k.ty());
                out.push(let_(t, use_(x)));
                out.extend(self.settle(st, &self.closed()));
                out.push(ret(if k.plain() { copy(t) } else { mov(t) }));
            }
            Some((_, None)) => out.push(unreachable()),
            None => {
                out.extend(self.settle(st, &self.closed()));
                out.push(ret_unit());
            }
        }
        self.heads = heads;
        out
    }

    /// Close several paths so that they agree on what is live.
    fn join(&mut self, st: &mut State, mut paths: Vec<(State, Block, Exit)>) -> Vec<Block> {
        let n = st.len();
        let falls: Vec<State> = paths.iter().filter(|p| p.2 == Exit::Fall).map(|p| p.0.clone()).collect();
        for i in 0..n {
            for h in 0..2 {
                st[i][h] = falls.iter().all(|s| s[i][h]);
            }
            if self.vars[i].k != Pair && st[i] != FULL {
                st[i] = GONE;
            }
        }
        for (s, code, exit) in &mut paths {
            if *exit == Exit::Fall {
                let more = self.settle(s, st);
                code.extend(more);
            }
        }
        paths.into_iter().map(|p| p.1).collect()
    }

    /// One nested path. Its own variables end with it.
    fn path(&mut self, st: &State, depth: usize, exit: Exit) -> (State, Block, Exit) {
        let mut s = st.clone();
        let mut code = self.block(&mut s, depth, exit, false);
        self.close(&mut s, st.len(), exit, &mut code);
        (s, code, exit)
    }

    fn close(&mut self, s: &mut State, n: usize, exit: Exit, code: &mut Block) {
        if exit == Exit::Fall {
            let to = s[..n].to_vec();
            code.extend(self.settle(s, &to));
        }
        s.truncate(n);
        self.vars.truncate(n);
        self.turns.truncate(n);
    }

    /// How a nested path ends. One path always falls through.
    fn ending(&mut self) -> Exit {
        let d = self.heads.len();
        match self.dice.below(12) {
            0 => Exit::Return,
            1 if d > 0 => Exit::Leave(self.dice.below(d) as u32),
            2 if d > 0 => Exit::Again(self.dice.below(d) as u32),
            _ => Exit::Fall,
        }
    }

    /// An element of an array, with its check.
    fn element(&mut self, root: Place) -> (Stmt, Place) {
        let d = self.f.temp(Size.ty());
        let sizes: Vec<usize> = (0..self.vars.len()).filter(|i| self.vars[*i].k == Size).collect();
        let index = if !sizes.is_empty() && self.dice.chance(60) {
            copy(self.vars[self.dice.one(&sizes)].id)
        } else {
            cint(if self.dice.chance(4) { 2 } else { self.dice.below(2) as i128 }, IntTy::Usize)
        };
        (bounds_check(d, index, root.clone()), pl_index(root, d))
    }

    /// A byte inside variable `i`, with the checks on the way.
    fn inner(&mut self, st: &State, i: usize) -> Option<(Block, Place)> {
        let (x, k) = (pl(self.vars[i].id), self.vars[i].k);
        let whole = st[i] == FULL || self.slips();
        match k {
            Byte => Some((vec![], x)),
            Cell if whole => Some((vec![], pl_deref(x))),
            Pair => {
                let n = self.dice.below(2);
                (st[i][n] || self.slips()).then(|| (vec![], pl_deref(self.half(i, n))))
            }
            Opt if whole => Some((vec![variant_check(x.clone(), 1)], pl_deref(pl_payload(x, 1, 0)))),
            Parcel if whole => {
                let (n, field) = self.dice.one(&[(1, 0), (2, 0), (2, 1), (2, 2)]);
                let part = pl_payload(x.clone(), n, field);
                Some((vec![variant_check(x, n)], if field == 1 { part } else { pl_deref(part) }))
            }
            Row | Cells if whole => {
                let (check, e) = self.element(x);
                let part = pl_payload(e.clone(), 1, 0);
                Some((vec![check, variant_check(e, 1)], if k == Row { part } else { pl_deref(part) }))
            }
            _ => None,
        }
    }

    fn condition(&mut self) -> (Block, Operand) {
        let flags: Vec<LocalId> = self.vars.iter().filter(|x| x.k == Flag).map(|x| x.id).collect();
        if !flags.is_empty() && self.dice.chance(60) {
            return (vec![], copy(self.dice.one(&flags)));
        }
        let bytes: Vec<LocalId> = self.vars.iter().filter(|x| x.k == Byte).map(|x| x.id).collect();
        let t = self.f.temp(Ty::Bool);
        let op = self.dice.one(&[BinOp::Eq, BinOp::Lt, BinOp::Gt]);
        (vec![let_(t, bin(op, copy(self.dice.one(&bytes)), int(self.dice.below(4) as i128)))], copy(t))
    }

    fn action(&mut self, st: &mut State, depth: usize) -> Option<Block> {
        let state = st.clone();
        let mutable = |g: &Self, i: usize| g.vars[i].mutable;
        match self.dice.below(24) {
            0 | 1 => {
                let k = self.dice.one(&OWNERS);
                let i = self.pick(k, |g, i| state[i] == FULL && (g.spare(i, false) || matches!(k, Opt | Parcel | Cells) && mutable(g, i)))?;
                st[i] = GONE;
                self.turns[i] += 1;
                Some(vec![drop_(pl(self.vars[i].id))])
            }
            2 => {
                let n = self.dice.below(2);
                let i = self.pick(Pair, |g, i| state[i][n] && mutable(g, i) && g.spare(i, false))?;
                st[i][n] = false;
                self.turns[i] += 1;
                Some(vec![drop_(self.half(i, n))])
            }
            3 | 4 => {
                // Fill an empty variable, or replace a plain one.
                let k = self.dice.one(&[Byte, Flag, Size, Row, Cell, Opt, Pair, Parcel, Cells]);
                let i = self.pick(k, |g, i| mutable(g, i) && (state[i] == GONE || k.plain()))?;
                let (mut code, x) = self.build(st, k, false)?;
                st[i] = FULL;
                self.turns[i] += 1;
                code.push(assign(pl(self.vars[i].id), x));
                Some(code)
            }
            5 => {
                let n = self.dice.below(2);
                let i = self.pick(Pair, |g, i| mutable(g, i) && !state[i][n] && state[i][1 - n])?;
                let (mut code, x) = self.build(st, Cell, false)?;
                st[i][n] = true;
                self.turns[i] += 1;
                code.push(assign(self.half(i, n), x));
                Some(code)
            }
            6 => {
                // Exchange a whole value, also behind a loan.
                let k = self.dice.one(&OWNERS);
                let i = self.pick(k, |g, i| mutable(g, i) && state[i] == FULL && !g.vars[i].kept)?;
                self.lent = vec![i];
                self.alone = vec![i];
                let (mut code, x) = self.make(st, k, false)?;
                self.turns[i] += 1;
                code.extend([drop_(pl(self.vars[i].id)), assign(pl(self.vars[i].id), x)]);
                Some(code)
            }
            7..=9 => {
                // Read or write inside a variable, and perhaps something between
                // the checks and the use.
                let i = self.dice.below(self.vars.len());
                let (mut code, place) = self.inner(st, i)?;
                let n = st.len();
                let before = self.turns[i];
                if self.dice.chance(25) {
                    code.extend(self.action(st, 0)?);
                }
                let still = self.turns[i] == before && i < n;
                if !still && !self.slips() {
                    return None;
                }
                if (mutable(self, i) || self.slips()) && self.dice.chance(50) {
                    code.push(assign(place, int(self.dice.below(8) as i128)));
                } else {
                    let t = self.f.temp(byte());
                    code.push(let_(t, Rvalue::Load(place)));
                    self.enter(st, t, Byte, None, false);
                }
                Some(code)
            }
            10 if depth > 0 => {
                let (mut out, cond) = self.condition();
                let ending = self.ending();
                let turn = self.dice.chance(50);
                let paths = if turn { [Exit::Fall, ending] } else { [ending, Exit::Fall] }.map(|x| self.path(&state, depth - 1, x));
                let mut sides = self.join(st, paths.into()).into_iter();
                out.push(if_(cond, sides.next()?, sides.next()?));
                Some(out)
            }
            11 | 12 if depth > 0 => {
                // Take an option or an enum apart.
                let k = self.dice.one(&[Opt, Parcel]);
                let i = self.pick(k, |g, i| state[i] == FULL && g.spare(i, false))?;
                st[i] = GONE;
                self.turns[i] += 1;
                let before = st.clone();
                let mut order = if k == Opt { vec![0, 1] } else { vec![0, 1, 2] };
                if self.dice.chance(50) {
                    order.reverse();
                }
                let wild = self.dice.chance(20);
                let last = order.len() - 1;
                let (mut pats, mut paths) = (vec![], vec![]);
                for (j, fields) in order.into_iter().enumerate() {
                    let mut s = before.clone();
                    let exit = if j == 0 { Exit::Fall } else { self.ending() };
                    let mut binds = vec![];
                    for part in 0..fields {
                        if part == 1 {
                            binds.push(None);
                        }
                        let x = self.f.temp(cell());
                        binds.push(self.dice.chance(75).then_some(x));
                        if binds.last() != Some(&None) {
                            self.enter(&mut s, x, Cell, None, false);
                        }
                    }
                    let pat = if wild && j == last {
                        s.truncate(before.len());
                        self.vars.truncate(before.len());
                        self.turns.truncate(before.len());
                        Pattern::Wildcard
                    } else if k == Opt && fields == 0 {
                        Pattern::None
                    } else {
                        Pattern::Bind { variant: fields as u32, binds }
                    };
                    let mut code = self.block(&mut s, depth - 1, exit, false);
                    self.close(&mut s, before.len(), exit, &mut code);
                    pats.push(pat);
                    paths.push((s, code, exit));
                }
                let bodies = self.join(st, paths);
                Some(vec![switch(mov(self.vars[i].id), pats.into_iter().zip(bodies).collect())])
            }
            13 if depth > 0 && self.heads.is_empty() => {
                // A counted loop.
                let left = self.f.local_mut("left", byte());
                let (more, less) = (self.f.temp(Ty::Bool), self.f.temp(byte()));
                let times = 1 + self.dice.below(3) as i128;
                self.heads.push(state.clone());
                let mut body = vec![let_(less, bin(BinOp::SubWrap, copy(left), int(1))), assign(pl(left), copy(less))];
                let mut s = state.clone();
                body.extend(self.block(&mut s, depth - 1, Exit::Fall, false));
                body.extend(self.settle(&mut s, &state));
                self.close(&mut s, state.len(), Exit::Fall, &mut body);
                self.heads.pop();
                let test = vec![let_(more, bin(BinOp::Gt, copy(left), int(0)))];
                Some(vec![let_(left, use_(int(times))), while_(test, copy(more), vec![], vec![], body)])
            }
            14..=23 => {
                let later = self.sigs.len() - self.me - 1;
                if later == 0 || self.dice.chance(30) {
                    return if depth > 0 { self.recursion(st) } else { None };
                }
                let target = self.me + 1 + self.dice.below(later);
                self.call(st, target, None)
            }
            _ => None,
        }
    }

    /// The function calls itself while its first parameter is positive.
    fn recursion(&mut self, st: &mut State) -> Option<Block> {
        let fuel = self.vars[0].id;
        let (more, less) = (self.f.temp(Ty::Bool), self.f.temp(byte()));
        let n = st.len();
        let mut s = st.clone();
        let mut code = vec![let_(less, bin(BinOp::SubWrap, copy(fuel), int(1)))];
        // Without the decrement the depth limit ends the run.
        let next = if self.dice.chance(8) { fuel } else { less };
        code.extend(self.call(&mut s, self.me, Some(next))?);
        self.close(&mut s, n, Exit::Fall, &mut code);
        let other = (st.clone(), vec![], Exit::Fall);
        let mut sides = self.join(st, vec![(s, code, Exit::Fall), other]).into_iter();
        let test = let_(more, bin(BinOp::Gt, copy(fuel), int(0)));
        Some(vec![test, if_(copy(more), sides.next()?, sides.next()?)])
    }

    /// A place of kind `k` to lend.
    fn loan(&mut self, st: &State, k: K, alone: bool, code: &mut Block) -> Option<Place> {
        let state = st.clone();
        let free = |g: &Self, i: usize| if alone { g.vars[i].mutable && !g.lent.contains(&i) } else { !g.alone.contains(&i) };
        let deep = self.family == Family::Places && self.dice.chance(75);
        // Another part of a root that has only lent parts is still free.
        let other = |g: &Self, i: usize, n: usize| free(g, i) || (g.vars[i].mutable || !alone) && g.parts.iter().any(|x| *x == (i, n));
        let place = if deep && k == Cell {
            let n = self.dice.below(2);
            let i = self.pick(Pair, |g, i| state[i][n] && other(g, i, 1 - n))?;
            self.parts.retain(|x| x.0 != i);
            if !self.lent.contains(&i) {
                self.parts.push((i, n));
            }
            (i, self.half(i, n))
        } else if deep && k == Opt {
            let i = self.pick(Cells, |g, i| state[i] == FULL && other(g, i, 2))?;
            if !self.lent.contains(&i) {
                self.parts.push((i, 2));
            }
            let (check, e) = self.element(pl(self.vars[i].id));
            code.push(check);
            (i, e)
        } else if deep && k == Byte {
            let all: Vec<usize> = (0..st.len()).filter(|i| free(self, *i)).collect();
            if all.is_empty() {
                return None;
            }
            let i = self.dice.one(&all);
            let (more, place) = self.inner(st, i)?;
            code.extend(more);
            (i, place)
        } else {
            let i = self.pick(k, |g, i| state[i] == FULL && free(g, i))?;
            (i, pl(self.vars[i].id))
        };
        self.lent.push(place.0);
        if alone {
            self.alone.push(place.0);
        }
        Some(place.1)
    }

    fn call(&mut self, st: &mut State, target: usize, fuel: Option<LocalId>) -> Option<Block> {
        let Sig { params, ret } = self.sigs[target].clone();
        (self.lent, self.alone, self.parts) = (vec![], vec![], vec![]);
        let (mut code, mut args) = (vec![], vec![]);
        for (n, (k, mode)) in params.into_iter().enumerate() {
            args.push(match (mode, fuel) {
                (_, Some(x)) if n == 0 => Arg::Value(copy(x)),
                (ParamMode::Value, _) => {
                    let (more, x) = self.make(st, k, false)?;
                    code.extend(more);
                    Arg::Value(x)
                }
                (ParamMode::Ref, _) => Arg::Shared(self.loan(st, k, false, &mut code)?),
                _ => Arg::Mut(self.loan(st, k, true, &mut code)?),
            });
        }
        for i in std::mem::take(&mut self.alone) {
            self.turns[i] += 1;
        }
        self.lent.clear();
        if self.dice.chance(self.slip) {
            // Two arguments change places.
            let (a, b) = (self.dice.below(args.len()), self.dice.below(args.len()));
            args.swap(a, b);
        }
        let dst = ret.map(|k| (k, self.f.temp(k.ty())));
        code.push(call(dst.map(|x| x.1), FnId(target as u32), args));
        if let Some((k, t)) = dst {
            let i = self.enter(st, t, k, None, false);
            // Often the result moves on to an empty variable.
            let state = st.clone();
            if self.dice.chance(40) {
                if let Some(j) = self.pick(k, |g, j| g.vars[j].mutable && (state[j] == GONE || k.plain())) {
                    code.push(assign(pl(self.vars[j].id), if k.plain() { copy(t) } else { mov(t) }));
                    self.turns[j] += 1;
                    st[j] = FULL;
                    if !k.plain() {
                        st[i] = GONE;
                    }
                }
            }
        }
        Some(code)
    }
}

pub fn group(dice: &mut Dice, family: Family, slip: u64) -> Group {
    let n = 2 + dice.below(3);
    let sigs: Vec<Sig> = (0..n).map(|k| signature(dice, family, k == 0)).collect();
    let fns = (0..n).map(|k| function(dice, family, slip, &sigs, k)).collect();
    let rows = (0..8).map(|r| sigs[0].params.iter().enumerate().map(|(i, x)| x.0.value(r, 10 * i as i128)).collect()).collect();
    Group { fns, depth: dice.one(&[2, 5, 8, 12]), rows }
}

pub fn mixed(folder: &Path, family: Family, count: usize) {
    let name = match family { Family::Values => "values", Family::Roots => "roots", Family::Places => "places" };
    let mut dice = Dice(20_261_224 + family as u64);
    for k in 0..count {
        let mut batch = Batch::new(folder, &format!("{name}_{k:03}"), types);
        for _ in 0..3 {
            // The decoder on the Lean side reads lists of fewer than 250 entries.
            let small = |g: &Group| g.fns.iter().all(|f| f.locals.len() <= 200);
            let g = std::iter::repeat_with(|| group(&mut dice, family, [0, 1, 2, 3][k % 4])).find(small);
            batch.add(g.unwrap());
        }
        batch.write();
    }
}

/// Small programs, one per rule. Each is a group in a batch of its own.
pub struct Cases<'a> {
    pub folder: &'a Path,
}

pub const V: ParamMode = ParamMode::Value;
pub const R: ParamMode = ParamMode::Ref;
pub const W: ParamMode = ParamMode::RefMut;

pub fn func(k: usize, params: &[(Ty, ParamMode)], ret: Ty, body: impl FnOnce(&mut FnBuilder, &[LocalId]) -> Block) -> Func {
    let mut f = FnBuilder::new(M, &format!("f{k}"), ret);
    f.without_termination().public();
    filled(f, params, body)
}

/// The same without the flag for divergence.
fn total(k: usize, params: &[(Ty, ParamMode)], ret: Ty, body: impl FnOnce(&mut FnBuilder, &[LocalId]) -> Block) -> Func {
    let mut f = FnBuilder::new(M, &format!("f{k}"), ret);
    f.public();
    filled(f, params, body)
}

fn filled(mut f: FnBuilder, params: &[(Ty, ParamMode)], body: impl FnOnce(&mut FnBuilder, &[LocalId]) -> Block) -> Func {
    let ids: Vec<LocalId> = params.iter().enumerate().map(|(i, (t, m))| f.param(&format!("p{i}"), t.clone(), *m)).collect();
    let code = body(&mut f, &ids);
    f.finish(code)
}

pub fn give(l: LocalId) -> Arg {
    Arg::Value(mov(l))
}
pub fn same(l: LocalId) -> Arg {
    Arg::Value(copy(l))
}
pub fn look(l: LocalId) -> Arg {
    Arg::Shared(pl(l))
}
pub fn lend(l: LocalId) -> Arg {
    Arg::Mut(pl(l))
}
pub fn go(dst: Option<LocalId>, k: u32, args: Vec<Arg>) -> Stmt {
    call(dst, FnId(k), args)
}

impl Cases<'_> {
    pub fn put(&self, name: &str, depth: u32, rows: Vec<Vec<Value>>, fns: Vec<Func>) {
        let mut batch = Batch::new(self.folder, &format!("case_{name}"), types);
        batch.add(Group { fns, depth, rows });
        batch.write();
    }

    pub fn values(&self) {
        let cells = |n: usize| vec![(0..n).map(|k| held(10 + k as i128)).collect::<Vec<_>>()];
        let flags = || [false, true].map(|c| vec![Value::Bool(c), held(10)]).to_vec();
        // Returns its box.
        let echo = |k| func(k, &[(cell(), V)], cell(), |_, x| vec![ret(mov(x[0]))]);
        let sink = |k| func(k, &[(cell(), V)], Ty::Unit, |_, x| vec![drop_(pl(x[0])), ret_unit()]);
        let deep = || func(0, &[(Ty::Bool, V), (cell(), V)], cell(), |f, x| {
            let t = f.temp(cell());
            let again = vec![go(Some(t), 0, vec![same(x[0]), give(x[1])]), ret(mov(t))];
            vec![if_(copy(x[0]), again, vec![]), ret(mov(x[1]))]
        });
        for depth in [0, 1, 7] {
            self.put(&format!("deep_{depth}"), depth, flags(), vec![deep()]);
        }
        let chain = || {
            let next = |k: u32| func(k as usize, &[(cell(), V)], cell(), |f, x| {
                let t = f.temp(cell());
                vec![go(Some(t), k + 1, vec![give(x[0])]), ret(mov(t))]
            });
            vec![next(0), next(1), echo(2)]
        };
        for depth in [2, 3] {
            self.put(&format!("chain_{depth}"), depth, cells(1), chain());
        }
        let pair = || func(1, &[(cell(), V), (cell(), V)], cell(), |_, x| vec![drop_(pl(x[0])), ret(mov(x[1]))]);
        let both = |a: usize, b: usize| func(0, &[(cell(), V), (cell(), V)], cell(), |f, x| {
            let t = f.temp(cell());
            let mut code = vec![go(Some(t), 1, vec![give(x[a]), give(x[b])])];
            if a == b {
                code.push(drop_(pl(x[1 - a])));
            }
            code.push(ret(mov(t)));
            code
        });
        self.put("in_order", 3, cells(2), vec![both(0, 1), pair()]);
        self.put("crossed", 3, cells(2), vec![both(1, 0), pair()]);
        self.put("moved_twice", 3, cells(2), vec![both(0, 0), pair()]);
        let one = |tail: fn(LocalId) -> Block| func(0, &[(cell(), V)], Ty::Unit, |_, x| {
            let mut code = vec![go(None, 1, vec![give(x[0])])];
            code.extend(tail(x[0]));
            code.push(ret_unit());
            code
        });
        self.put("consumed", 3, cells(1), vec![one(|_| vec![]), sink(1)]);
        self.put("dropped_after", 3, cells(1), vec![one(|x| vec![drop_(pl(x))]), sink(1)]);
        self.put("callee_leaks", 3, cells(1), vec![one(|_| vec![]), func(1, &[(cell(), V)], Ty::Unit, |_, _| vec![ret_unit()])]);
        self.put("result_lost", 3, cells(1), vec![one(|_| vec![]), echo(1)]);
        self.put("no_result", 3, cells(1), vec![
            func(0, &[(cell(), V)], cell(), |f, x| {
                let t = f.temp(cell());
                vec![go(Some(t), 1, vec![give(x[0])]), ret(mov(t))]
            }),
            sink(1),
        ]);
        self.put("named_result", 3, cells(1), vec![
            func(0, &[(cell(), V)], cell(), |f, x| {
                let t = f.local("t", cell());
                vec![go(Some(t), 1, vec![give(x[0])]), ret(mov(t))]
            }),
            echo(1),
        ]);
        self.put("wrong_type", 3, vec![vec![Value::Bool(true)]], vec![
            func(0, &[(Ty::Bool, V)], Ty::Unit, |_, x| vec![go(None, 1, vec![same(x[0])]), ret_unit()]),
            func(1, &[(byte(), V)], Ty::Unit, |_, _| vec![ret_unit()]),
        ]);
        self.put("missing_argument", 3, cells(1), vec![
            func(0, &[(cell(), V)], cell(), |f, x| {
                let t = f.temp(cell());
                vec![go(Some(t), 1, vec![give(x[0])]), ret(mov(t))]
            }),
            pair(),
        ]);
        let round = |keep: bool| func(0, &[(byte(), V), (cell(), V)], cell(), |f, p| {
            let (n, x) = (f.local_mut("n", byte()), f.local_mut("x", cell()));
            let (more, less, t) = (f.temp(Ty::Bool), f.temp(byte()), f.temp(cell()));
            let mut body = vec![let_(less, bin(BinOp::SubWrap, copy(n), int(1))), assign(pl(n), copy(less))];
            body.push(go(Some(t), 1, vec![give(x)]));
            body.push(if keep { assign(pl(x), mov(t)) } else { drop_(pl(t)) });
            let head = vec![let_(more, bin(BinOp::Gt, copy(n), int(0)))];
            vec![let_(n, use_(copy(p[0]))), let_(x, use_(mov(p[1]))), while_(head, copy(more), vec![], vec![], body), ret(mov(x))]
        });
        let turns = || [0, 1, 3].map(|n| vec![u(n), held(10)]).to_vec();
        self.put("loop_returns", 3, turns(), vec![round(true), echo(1)]);
        self.put("loop_consumes", 3, turns(), vec![round(false), echo(1)]);
        // The callee faults after it took the box.
        let choose = || func(1, &[(maybe(cell()), V)], byte(), |f, x| {
            let t = f.temp(byte());
            let at = pl_deref(pl_payload(pl(x[0]), 1, 0));
            vec![variant_check(pl(x[0]), 1), let_(t, Rvalue::Load(at)), drop_(pl(x[0])), ret(copy(t))]
        });
        self.put("callee_faults", 3, vec![vec![some(held(10))], vec![none()]], vec![
            func(0, &[(maybe(cell()), V)], byte(), |f, x| {
                let t = f.temp(byte());
                vec![go(Some(t), 1, vec![give(x[0])]), ret(copy(t))]
            }),
            choose(),
        ]);
        // Rules of the call graph, which the static checker leaves out.
        let swing = |k: usize, to| func(k, &[(Ty::Bool, V), (cell(), V)], cell(), |f, x| {
            let t = f.temp(cell());
            vec![if_(copy(x[0]), vec![go(Some(t), to, vec![same(x[0]), give(x[1])]), ret(mov(t))], vec![]), ret(mov(x[1]))]
        });
        self.put("mutual", 4, flags(), vec![swing(0, 1), swing(1, 0)]);
        let caller = total(0, &[(cell(), V)], Ty::Unit, |_, x| vec![go(None, 1, vec![give(x[0])]), ret_unit()]);
        self.put("total_caller", 3, cells(1), vec![caller, sink(1)]);
    }

    pub fn roots(&self) {
        let opt = || maybe(cell());
        let row = || vec![vec![some(held(10)), some(held(11))], vec![none(), some(held(11))]];
        // Empties the option behind its loan.
        let clear = |k| func(k, &[(opt(), W)], Ty::Unit, |f, x| {
            let t = f.temp(opt());
            vec![drop_(pl(x[0])), let_(t, Rvalue::None), assign(pl(x[0]), mov(t)), ret_unit()]
        });
        let watch = |k| func(k, &[(opt(), R)], Ty::Unit, |_, _| vec![ret_unit()]);
        // Two options in locals, a check of the first, then `mid`, then a read.
        let around = |mid: fn(LocalId, LocalId) -> Block| func(0, &[(opt(), V), (opt(), V)], byte(), |f, p| {
            let (x, y, t) = (f.local_mut("x", opt()), f.local_mut("y", opt()), f.temp(byte()));
            let mut code = vec![let_(x, use_(mov(p[0]))), let_(y, use_(mov(p[1]))), variant_check(pl(x), 1)];
            code.extend(mid(x, y));
            code.extend([let_(t, Rvalue::Load(pl_deref(pl_payload(pl(x), 1, 0)))), drop_(pl(x)), drop_(pl(y)), ret(copy(t))]);
            code
        });
        self.put("variant_ended", 3, row(), vec![around(|x, _| vec![go(None, 1, vec![lend(x)])]), clear(1)]);
        self.put("variant_other", 3, row(), vec![around(|_, y| vec![go(None, 1, vec![lend(y)])]), clear(1)]);
        self.put("variant_again", 3, row(), vec![around(|x, _| vec![go(None, 1, vec![lend(x)]), variant_check(pl(x), 1)]), clear(1)]);
        self.put("variant_shared", 3, row(), vec![around(|x, _| vec![go(None, 1, vec![look(x)])]), watch(1)]);
        self.put("variant_deeper", 4, row(), vec![
            around(|x, _| vec![go(None, 1, vec![lend(x)])]),
            func(1, &[(opt(), W)], Ty::Unit, |_, x| vec![go(None, 2, vec![lend(x[0])]), ret_unit()]),
            clear(2),
        ]);
        // The length of an array does not change behind a loan.
        self.put("index_kept", 3, (0..3).map(|i| vec![Row.value(0, 20), at(i)]).collect(), vec![
            func(0, &[(Row.ty(), V), (Size.ty(), V)], byte(), |f, p| {
                let (x, i, t) = (f.local_mut("x", Row.ty()), f.temp(Size.ty()), f.temp(byte()));
                let e = pl_index(pl(x), i);
                vec![
                    let_(x, use_(copy(p[0]))),
                    bounds_check(i, copy(p[1]), pl(x)),
                    go(None, 1, vec![lend(x)]),
                    variant_check(e.clone(), 1),
                    let_(t, Rvalue::Load(pl_payload(e, 1, 0))),
                    ret(copy(t)),
                ]
            }),
            func(1, &[(Row.ty(), W)], Ty::Unit, |f, x| {
                let (a, r) = (f.temp(maybe(byte())), f.temp(Row.ty()));
                let fresh = Rvalue::Array(vec![copy(a), copy(a)]);
                vec![let_(a, Rvalue::Some(int(3))), let_(r, fresh), assign(pl(x[0]), copy(r)), ret_unit()]
            }),
        ]);
        // Two arguments on one root.
        let main = |t: Ty, args: fn(LocalId) -> Vec<Arg>, kept: bool| func(0, &[(t.clone(), V)], Ty::Unit, |f, p| {
            let x = f.local_mut("x", t.clone());
            let plain = t == byte();
            let mut code = vec![let_(x, use_(if plain { copy(p[0]) } else { mov(p[0]) })), go(None, 1, args(x))];
            if !plain && kept {
                code.push(drop_(pl(x)));
            }
            code.push(ret_unit());
            code
        });
        let idle = |t: Ty, a, b| func(1, &[(t.clone(), a), (t, b)], Ty::Unit, move |_, x| {
            let mut code: Block = [(a, x[0]), (b, x[1])].iter().filter(|y| y.0 == V).map(|y| drop_(pl(y.1))).collect();
            code.push(ret_unit());
            code
        });
        let cells = || vec![vec![held(10)]];
        self.put("shared_shared", 3, cells(), vec![main(cell(), |x| vec![look(x), look(x)], true), idle(cell(), R, R)]);
        self.put("shared_mut", 3, cells(), vec![main(cell(), |x| vec![look(x), lend(x)], true), idle(cell(), R, W)]);
        self.put("mut_shared", 3, cells(), vec![main(cell(), |x| vec![lend(x), look(x)], true), idle(cell(), W, R)]);
        self.put("mut_mut", 3, cells(), vec![main(cell(), |x| vec![lend(x), lend(x)], true), idle(cell(), W, W)]);
        self.put("shared_moved", 3, cells(), vec![main(cell(), |x| vec![look(x), give(x)], false), idle(cell(), R, V)]);
        self.put("moved_mut", 3, cells(), vec![main(cell(), |x| vec![give(x), lend(x)], true), idle(cell(), V, W)]);
        let calm = |a, b| func(1, &[(byte(), a), (byte(), b)], Ty::Unit, |_, _| vec![ret_unit()]);
        self.put("copied_mut", 3, vec![vec![u(3)]], vec![main(byte(), |x| vec![same(x), lend(x)], true), calm(V, W)]);
        self.put("mut_copied", 3, vec![vec![u(3)]], vec![main(byte(), |x| vec![lend(x), same(x)], true), calm(W, V)]);
        self.put("shared_copied", 3, vec![vec![u(3)]], vec![main(byte(), |x| vec![look(x), same(x)], true), calm(R, V)]);
        // What a callee may do with its loans.
        let callee = |t: Ty, m, body: fn(&mut FnBuilder, LocalId) -> Block| {
            vec![
                match m {
                    R => main(t.clone(), |x| vec![look(x)], true),
                    _ => main(t.clone(), |x| vec![lend(x)], true),
                },
                func(1, &[(t, m)], Ty::Unit, |f, x| body(f, x[0])),
            ]
        };
        self.put("loan_emptied", 3, cells(), callee(cell(), W, |_, x| vec![drop_(pl(x)), ret_unit()]));
        self.put("loan_moved", 3, cells(), callee(cell(), W, |f, x| {
            let t = f.temp(cell());
            vec![let_(t, use_(mov(x))), assign(pl(x), mov(t)), ret_unit()]
        }));
        self.put("loan_written", 3, cells(), callee(cell(), W, |_, x| vec![assign(pl_deref(pl(x)), int(9)), ret_unit()]));
        self.put("shared_dropped", 3, cells(), callee(cell(), R, |_, x| vec![drop_(pl(x)), ret_unit()]));
        self.put("shared_written", 3, cells(), callee(cell(), R, |_, x| vec![assign(pl_deref(pl(x)), int(9)), ret_unit()]));
        let mut taken = callee(cell(), R, |_, x| vec![go(None, 2, vec![lend(x)]), ret_unit()]);
        taken.push(func(2, &[(cell(), W)], Ty::Unit, |_, _| vec![ret_unit()]));
        self.put("shared_taken", 4, cells(), taken);
        let mut seen = callee(cell(), W, |_, x| vec![go(None, 2, vec![look(x)]), ret_unit()]);
        seen.push(func(2, &[(cell(), R)], Ty::Unit, |_, _| vec![ret_unit()]));
        self.put("loan_shared", 4, cells(), seen);
        // A lent local has to be writable, whole and of the exact type.
        self.put("fixed_lent", 3, cells(), vec![
            func(0, &[(cell(), V)], Ty::Unit, |_, x| vec![go(None, 1, vec![lend(x[0])]), drop_(pl(x[0])), ret_unit()]),
            func(1, &[(cell(), W)], Ty::Unit, |_, _| vec![ret_unit()]),
        ]);
        self.put("half_lent", 3, vec![vec![Pair.value(0, 10)]], vec![
            func(0, &[(Pair.ty(), V)], Ty::Unit, |f, p| {
                let x = f.local_mut("x", Pair.ty());
                vec![let_(x, use_(mov(p[0]))), drop_(pl_field(x, &[0])), go(None, 1, vec![look(x)]), drop_(pl_field(x, &[1])), ret_unit()]
            }),
            func(1, &[(Pair.ty(), R)], Ty::Unit, |_, _| vec![ret_unit()]),
        ]);
        self.put("mode_mixed", 3, cells(), vec![main(cell(), |x| vec![lend(x)], true), func(1, &[(cell(), R)], Ty::Unit, |_, _| vec![ret_unit()])]);
        // The depth limit, with a loan in every activation.
        let deep = || func(1, &[(Ty::Bool, V), (cell(), W)], Ty::Unit, |_, x| {
            let again = vec![go(None, 1, vec![same(x[0]), lend(x[1])])];
            vec![assign(pl_deref(pl(x[1])), int(5)), if_(copy(x[0]), again, vec![]), ret_unit()]
        });
        let start = func(0, &[(Ty::Bool, V), (cell(), V)], cell(), |f, p| {
            let x = f.local_mut("x", cell());
            vec![let_(x, use_(mov(p[1]))), go(None, 1, vec![same(p[0]), lend(x)]), ret(mov(x))]
        });
        self.put("loan_deep", 5, [false, true].map(|c| vec![Value::Bool(c), held(10)]).to_vec(), vec![start, deep()]);
    }
}

fn main() {
    let args: Vec<_> = env::args_os().skip(1).collect();
    let folder = Path::new(&args[0]);
    let family = match args[1].to_str() {
        Some("values") => Family::Values,
        Some("roots") => Family::Roots,
        Some("places") => Family::Places,
        _ => panic!("a family is values, roots or places"),
    };
    // The last argument is the number of generated batches.
    let count = args[2].to_str().unwrap().parse().unwrap();
    let cases = Cases { folder };
    match family {
        Family::Values => cases.values(),
        _ => cases.roots(),
    }
    mixed(folder, family, count);
}
