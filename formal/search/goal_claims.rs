//! Goals with a known counterexample, given to the native checker.
//!
//! `goals.sh` adds this file to a copy of the compiler as a module. It takes the
//! goals of real programs and changes them. Then it looks for values that satisfy every
//! hypothesis of a changed goal and not its claim. The evaluator below follows
//! `formal/lean/Makoto/Prelude.lean` and shares no code with the checker. When the checker
//! accepts a goal that has such values, one of its rules is unsound.
use super::*;
use makoto_core::{Program, Ty, TypeDef};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::io::Write;
use ukehi::term::{app, int, not, Bid, Carrier, Op, Pat, Term};
use ukehi::{DefinitionBodies, Goal};

const NODES: usize = 3000;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n.max(1) as u64) as usize
    }
    fn chance(&mut self, percent: usize) -> bool {
        self.below(100) < percent
    }
    fn pick<'a, T>(&mut self, xs: &'a [T]) -> &'a T {
        &xs[self.below(xs.len())]
    }
}

#[derive(Clone, Debug, PartialEq)]
enum V {
    Int(i128),
    Truth(bool),
    Unit,
    List(Carrier, Vec<V>),
    Opt(Option<Box<V>>),
    Rec(Vec<(String, V)>),
    Case(String, Vec<V>),
}
type Env = HashMap<Bid, V>;

struct World<'a> {
    defs: &'a DefinitionBodies,
    enums: BTreeMap<Carrier, Vec<(String, Vec<Carrier>)>>,
    tags: BTreeMap<String, Carrier>,
    fields: BTreeMap<String, (Carrier, usize, usize)>,
}

fn simple(p: &Program, t: &Ty) -> Option<Carrier> {
    let all = |t: &Ty| simple(p, t).map(Box::new);
    Some(match t {
        Ty::Unit | Ty::Mutex(_) | Ty::Atomic(_) | Ty::Task(_) => Carrier::Unit,
        Ty::Bool => Carrier::Bool,
        Ty::Int(_) | Ty::BigInt | Ty::BigUint | Ty::MathInt | Ty::MathNat => Carrier::Int,
        Ty::Array(e, _) | Ty::Slice(e) | Ty::Seq(e) => Carrier::List(all(e)?),
        Ty::Option(e) => Carrier::Option(all(e)?),
        Ty::Box(e) | Ty::Shared(e) => simple(p, e)?,
        Ty::Vec(e) => Carrier::Vector(all(e)?),
        Ty::Refined(id) => match p.types.get(id.index())? {
            TypeDef::Refine(r) => simple(p, &r.base)?,
            _ => return None,
        },
        Ty::Enum(id) | Ty::Struct(id) => match p.types.get(id.index())? {
            TypeDef::Struct(s) if s.origin.is_none() => Carrier::Named { module: s.name.module.clone(), name: s.name.name.clone() },
            TypeDef::Enum(e) if e.origin.is_none() => Carrier::Named { module: e.name.module.clone(), name: e.name.name.clone() },
            _ => return None,
        },
        Ty::MathMap(..) | Ty::MathSet(_) => return None,
    })
}

impl<'a> World<'a> {
    fn new(p: &Program, defs: &'a DefinitionBodies) -> Self {
        let mut w = World { defs, enums: BTreeMap::new(), tags: BTreeMap::new(), fields: BTreeMap::new() };
        for d in &p.types {
            let TypeDef::Enum(e) = d else { continue };
            if e.origin.is_some() {
                continue;
            }
            let c = Carrier::Named { module: e.name.module.clone(), name: e.name.name.clone() };
            let rows = (0..e.variants.len())
                .map(|k| Some((e.variants[k].clone(), e.payload(k as u32).iter().map(|t| simple(p, t)).collect::<Option<Vec<_>>>()?)))
                .collect::<Option<Vec<_>>>();
            let Some(rows) = rows else { continue };
            w.tags.insert(format!("MakotoPkg.m_{}.tag_{}", e.name.module, e.name.name), c.clone());
            for (k, (_, tys)) in rows.iter().enumerate() {
                for i in 0..tys.len() {
                    w.fields.insert(format!("MakotoPkg.m_{}.field_{}_{k}_{i}", e.name.module, e.name.name), (c.clone(), k, i));
                }
            }
            w.enums.insert(c, rows);
        }
        w
    }

    fn default(&self, c: &Carrier, d: usize) -> Option<V> {
        if d > 24 {
            return None;
        }
        Some(match c {
            Carrier::Unit => V::Unit,
            Carrier::Bool | Carrier::Prop => V::Truth(false),
            Carrier::Int => V::Int(0),
            Carrier::List(e) => V::List((**e).clone(), vec![]),
            Carrier::Vector(e) => V::Rec(vec![("elems".into(), V::List((**e).clone(), vec![])), ("cap".into(), V::Int(0))]),
            Carrier::Option(_) => V::Opt(None),
            Carrier::Map(..) | Carrier::Set(_) => return None,
            Carrier::Named { .. } => {
                if let Some(rows) = self.enums.get(c) {
                    let (name, tys) = rows.first()?;
                    V::Case(name.clone(), tys.iter().map(|t| self.default(t, d + 1)).collect::<Option<_>>()?)
                } else {
                    let fs = self.defs.datatypes().fields(c)?;
                    V::Rec(fs.iter().map(|(k, t)| Some((k.clone(), self.default(t, d + 1)?))).collect::<Option<_>>()?)
                }
            }
        })
    }

    /// `None` says that the value is not known, never that it is false.
    fn eval(&self, t: &Term, env: &mut Env, fuel: &mut usize, d: usize) -> Option<V> {
        *fuel = fuel.checked_sub(1)?;
        if d > 220 {
            return None;
        }
        let d = d + 1;
        macro_rules! ev {
            ($t:expr) => {
                self.eval($t, env, fuel, d)
            };
        }
        let truth = |v: Option<V>| match v {
            Some(V::Truth(b)) => Some(b),
            _ => None,
        };
        let number = |v: Option<V>| match v {
            Some(V::Int(n)) => Some(n),
            _ => None,
        };
        Some(match t {
            Term::Var(id) => env.get(id)?.clone(),
            Term::Int(n) | Term::Nat(n) => V::Int(i128::try_from(n).ok()?),
            Term::True | Term::BTrue => V::Truth(true),
            Term::False | Term::BFalse => V::Truth(false),
            Term::Unit => V::Unit,
            Term::Ctor { variant, .. } => V::Case(variant.clone(), vec![]),
            Term::NoneLit(_) => V::Opt(None),
            Term::Not(a) | Term::BNot(a) => V::Truth(!truth(ev!(a))?),
            Term::Neg(a) => V::Int(number(ev!(a))?.checked_neg()?),
            Term::SpecFn { module, name } => self.call(module, name, vec![], fuel, d)?,
            Term::Infix(op @ (Op::And | Op::Or | Op::Imp), a, b) => {
                let a = truth(ev!(a));
                let stop = *op == Op::Or;
                match (op, a) {
                    (Op::Imp, Some(false)) => return Some(V::Truth(true)),
                    (Op::And | Op::Or, Some(x)) if x == stop => return Some(V::Truth(stop)),
                    _ => {}
                }
                let b = truth(ev!(b));
                match (op, a, b) {
                    (Op::And, _, Some(false)) => V::Truth(false),
                    (Op::Or | Op::Imp, _, Some(true)) => V::Truth(true),
                    (_, Some(_), Some(b)) => V::Truth(b),
                    _ => return None,
                }
            }
            Term::Infix(op, a, b) => {
                let (a, b) = (ev!(a)?, ev!(b)?);
                match op {
                    Op::Eq | Op::Iff => return Some(V::Truth(a == b)),
                    Op::Ne => return Some(V::Truth(a != b)),
                    _ => {}
                }
                let (V::Int(x), V::Int(y)) = (a, b) else { return None };
                match op {
                    Op::Add => V::Int(x.checked_add(y)?),
                    Op::Sub => V::Int(x.checked_sub(y)?),
                    Op::Mul => V::Int(x.checked_mul(y)?),
                    Op::Div => V::Int(if y == 0 { 0 } else { x.checked_div_euclid(y)? }),
                    Op::Mod => V::Int(if y == 0 { x } else { x.checked_rem_euclid(y)? }),
                    Op::Lt => V::Truth(x < y),
                    Op::Le => V::Truth(x <= y),
                    Op::Gt => V::Truth(x > y),
                    Op::Ge => V::Truth(x >= y),
                    _ => return None,
                }
            }
            Term::Ite(c, a, b) | Term::CIte(_, c, a, b) | Term::Dite(_, c, a, b) | Term::CDite(_, _, c, a, b) => {
                match truth(ev!(c)) {
                    Some(true) => ev!(a)?,
                    Some(false) => ev!(b)?,
                    None => {
                        let (a, b) = (ev!(a)?, ev!(b)?);
                        return (a == b).then_some(a);
                    }
                }
            }
            Term::Let(b, _, v, body) => {
                let v = ev!(v)?;
                let old = env.insert(b.id, v);
                let out = ev!(body);
                restore(env, b.id, old);
                out?
            }
            Term::Match(s, arms) => {
                let v = ev!(s)?;
                for (p, body) in arms {
                    match (p, &v) {
                        (Pat::Wild, _) | (Pat::None, V::Opt(None)) | (Pat::Some(None), V::Opt(Some(_))) => return ev!(body),
                        (Pat::Some(Some(b)), V::Opt(Some(x))) => {
                            let old = env.insert(b.id, (**x).clone());
                            let out = ev!(body);
                            restore(env, b.id, old);
                            return out;
                        }
                        (Pat::Ctor { variant, .. }, V::Case(k, _)) if variant == k => return ev!(body),
                        _ => {}
                    }
                }
                return None;
            }
            Term::Proj(a, k) => {
                let V::Rec(fs) = ev!(a)? else { return None };
                fs.into_iter().find(|(f, _)| f == k)?.1
            }
            Term::StructLit(c, fs) => {
                let mut row = fs.iter().map(|(k, x)| Some((k.clone(), ev!(x)?))).collect::<Option<Vec<_>>>()?;
                if let Some(decl) = self.defs.datatypes().fields(c) {
                    row.sort_by_key(|(k, _)| decl.iter().position(|(f, _)| f == k));
                }
                V::Rec(row)
            }
            Term::StructUpdate(a, k, x) => {
                let V::Rec(mut fs) = ev!(a)? else { return None };
                let x = ev!(x)?;
                fs.iter_mut().find(|(f, _)| f == k)?.1 = x;
                V::Rec(fs)
            }
            Term::ListLit(c, xs) => V::List(c.clone(), xs.iter().map(|x| ev!(x)).collect::<Option<_>>()?),
            Term::App(f, args) => {
                let xs = args.iter().map(|x| ev!(x)).collect::<Option<Vec<_>>>()?;
                match &**f {
                    Term::SpecFn { module, name } => self.call(module, name, xs, fuel, d)?,
                    Term::Ctor { variant, .. } => V::Case(variant.clone(), xs),
                    Term::Const(name) => self.constant(name, xs)?,
                    _ => return None,
                }
            }
            Term::Forall(b, c, body) => return self.quantified(true, b.id, c, body, env, fuel, d),
            Term::Exists(b, c, body) => return self.quantified(false, b.id, c, body, env, fuel, d),
            Term::Hole | Term::Type(_) | Term::Const(_) => return None,
        })
    }

    fn call(&self, module: &str, name: &str, xs: Vec<V>, fuel: &mut usize, d: usize) -> Option<V> {
        let (params, _, body) = self.defs.admitted_equation(module, name)?;
        if params.len() != xs.len() {
            return None;
        }
        self.eval(body, &mut params.iter().map(|(i, _)| *i).zip(xs).collect(), fuel, d)
    }

    fn constant(&self, name: &str, xs: Vec<V>) -> Option<V> {
        let word = |w: i128, signed: bool, x: i128| {
            let m = 1i128 << w;
            let x = x & (m - 1);
            if signed && w > 0 && x >= m / 2 { x - m } else { x }
        };
        Some(match (name, xs.as_slice()) {
            ("decide" | "Makoto.toBool", [V::Truth(b)]) => V::Truth(*b),
            ("some", [x]) => V::Opt(Some(Box::new(x.clone()))),
            ("Option.isSome", [V::Opt(x)]) => V::Truth(x.is_some()),
            ("Option.getD", [V::Opt(x), y]) => x.as_deref().unwrap_or(y).clone(),
            ("Makoto.Seq.len", [V::List(_, s)]) => V::Int(s.len() as i128),
            ("Makoto.Seq.get", [V::List(c, s), V::Int(i)]) => match usize::try_from(*i).ok().and_then(|i| s.get(i)) {
                Some(x) => x.clone(),
                None => self.default(c, 0)?,
            },
            ("Makoto.Seq.update", [V::List(c, s), V::Int(i), v]) => {
                let mut s = s.clone();
                if let Some(cell) = usize::try_from(*i).ok().and_then(|i| s.get_mut(i)) {
                    *cell = v.clone();
                }
                V::List(c.clone(), s)
            }
            ("Makoto.Seq.subrange", [V::List(c, s), V::Int(a), V::Int(b)]) => {
                let n = s.len() as i128;
                let lo = (*a).clamp(0, n);
                let hi = (*b).clamp(lo, n);
                V::List(c.clone(), s[lo as usize..hi as usize].to_vec())
            }
            ("Makoto.Seq.push", [V::List(c, s), v]) => V::List(c.clone(), s.iter().chain([v]).cloned().collect()),
            ("Makoto.Seq.concat", [V::List(c, s), V::List(_, t)]) => V::List(c.clone(), s.iter().chain(t).cloned().collect()),
            ("Makoto.V2.cap", [V::Rec(fs)]) => fs.iter().find(|(k, _)| k == "cap")?.1.clone(),
            ("Int.tdiv", [V::Int(a), V::Int(b)]) => V::Int(if *b == 0 { 0 } else { a.checked_div(*b)? }),
            ("Int.tmod", [V::Int(a), V::Int(b)]) => V::Int(if *b == 0 { *a } else { a.checked_rem(*b)? }),
            ("Makoto.pow2", [V::Int(k)]) if *k < 120 => V::Int(1 << (*k).max(0)),
            ("Makoto.band", [V::Int(w), V::Truth(s), V::Int(a), V::Int(b)]) if *w <= 64 => V::Int(word(*w, *s, a & b)),
            ("Makoto.bor", [V::Int(w), V::Truth(s), V::Int(a), V::Int(b)]) if *w <= 64 => V::Int(word(*w, *s, a | b)),
            ("Makoto.bxor", [V::Int(w), V::Truth(s), V::Int(a), V::Int(b)]) if *w <= 64 => V::Int(word(*w, *s, a ^ b)),
            ("List.replicate", [V::Int(n), v]) if *n <= 2048 => V::List(carrier_of(v)?, vec![v.clone(); *n as usize]),
            (_, [V::Case(k, args)]) => {
                if let Some(c) = self.tags.get(name) {
                    V::Int(self.enums[c].iter().position(|(v, _)| v == k)? as i128)
                } else {
                    let (c, variant, i) = self.fields.get(name)?;
                    let (wanted, tys) = &self.enums[c][*variant];
                    if wanted == k { args.get(*i)?.clone() } else { self.default(&tys[*i], 0)? }
                }
            }
            _ => return None,
        })
    }

    fn quantified(&self, all: bool, b: Bid, c: &Carrier, body: &Term, env: &mut Env, fuel: &mut usize, d: usize) -> Option<V> {
        let mut guards = vec![];
        guard_list(body, all, &mut guards);
        let mut whole = false;
        let mut values = vec![];
        match c {
            Carrier::Bool => {
                values = vec![V::Truth(false), V::Truth(true)];
                whole = true;
            }
            Carrier::Int => {
                let (mut lo, mut hi) = (None::<i128>, None::<i128>);
                for g in &guards {
                    let Term::Infix(op, x, y) = g else { continue };
                    let (op, bound) = match (x.as_ref(), y.as_ref()) {
                        (Term::Var(i), e) if *i == b => (*op, e),
                        (e, Term::Var(i)) if *i == b => (flip(*op), e),
                        _ => continue,
                    };
                    if mentions(bound, b) {
                        continue;
                    }
                    let Some(V::Int(n)) = self.eval(bound, env, fuel, d) else { continue };
                    match op {
                        Op::Le => hi = Some(hi.map_or(n, |h| h.min(n))),
                        Op::Lt => hi = Some(hi.map_or(n - 1, |h| h.min(n - 1))),
                        Op::Ge => lo = Some(lo.map_or(n, |l| l.max(n))),
                        Op::Gt => lo = Some(lo.map_or(n + 1, |l| l.max(n + 1))),
                        Op::Eq => (lo, hi) = (Some(lo.map_or(n, |l| l.max(n))), Some(hi.map_or(n, |h| h.min(n)))),
                        _ => {}
                    }
                }
                match (lo, hi) {
                    (Some(l), Some(h)) if h < l || h - l <= 300 => {
                        values = (l..=h).map(V::Int).collect();
                        whole = true;
                    }
                    _ => {
                        let l = lo.unwrap_or(-3);
                        values.extend((l..l + 6).chain(hi).map(V::Int));
                    }
                }
            }
            _ => {}
        }
        if !whole {
            for g in &guards {
                let Term::Infix(Op::Eq, x, y) = g else { continue };
                for (e, s) in [(x, y), (y, x)] {
                    let Term::App(f, args) = s.as_ref() else { continue };
                    if **f == Term::Const("some") && args.as_slice() == [Term::Var(b)] && !mentions(e, b) {
                        if let Some(V::Opt(o)) = self.eval(e, env, fuel, d) {
                            values = o.into_iter().map(|x| *x).collect();
                            whole = true;
                        }
                    }
                }
            }
        }
        for v in values {
            let old = env.insert(b, v);
            let out = self.eval(body, env, fuel, d);
            restore(env, b, old);
            match out {
                Some(V::Truth(x)) if x != all => return Some(V::Truth(!all)),
                Some(V::Truth(_)) => {}
                _ => whole = false,
            }
        }
        whole.then_some(V::Truth(all))
    }
}

fn restore(env: &mut Env, id: Bid, old: Option<V>) {
    match old {
        Some(v) => env.insert(id, v),
        None => env.remove(&id),
    };
}
fn carrier_of(v: &V) -> Option<Carrier> {
    Some(match v {
        V::Int(_) => Carrier::Int,
        V::Truth(_) => Carrier::Bool,
        V::Unit => Carrier::Unit,
        V::List(c, _) => Carrier::List(Box::new(c.clone())),
        _ => return None,
    })
}
fn flip(op: Op) -> Op {
    match op {
        Op::Le => Op::Ge,
        Op::Lt => Op::Gt,
        Op::Ge => Op::Le,
        Op::Gt => Op::Lt,
        o => o,
    }
}
fn conjuncts<'t>(t: &'t Term, out: &mut Vec<&'t Term>) {
    if let Term::Infix(Op::And, a, b) = t {
        conjuncts(a, out);
        conjuncts(b, out);
    } else {
        out.push(t);
    }
}
/// The conditions that a value must meet before the body says anything about it.
fn guard_list<'t>(t: &'t Term, all: bool, out: &mut Vec<&'t Term>) {
    match t {
        Term::Infix(Op::Imp, g, rest) if all => {
            conjuncts(g, out);
            guard_list(rest, all, out);
        }
        Term::Infix(Op::And, ..) if !all => conjuncts(t, out),
        Term::Ite(g, a, b) | Term::CIte(_, g, a, b) | Term::Dite(_, g, a, b) | Term::CDite(_, _, g, a, b)
            if **b == if all { Term::True } else { Term::False } =>
        {
            conjuncts(g, out);
            guard_list(a, all, out);
        }
        _ => {}
    }
}

/// Every direct subterm, in one order that both walks below use.
fn children(t: &Term) -> Vec<&Term> {
    match t {
        Term::App(_, xs) | Term::ListLit(_, xs) => xs.iter().collect(),
        Term::Infix(_, a, b) | Term::Let(_, _, a, b) | Term::StructUpdate(a, _, b) => vec![a, b],
        Term::Not(a) | Term::Neg(a) | Term::BNot(a) | Term::Proj(a, _) | Term::Forall(_, _, a) | Term::Exists(_, _, a) => vec![a],
        Term::Ite(a, b, c) | Term::Dite(_, a, b, c) | Term::CIte(_, a, b, c) | Term::CDite(_, _, a, b, c) => vec![a, b, c],
        Term::Match(s, arms) => std::iter::once(s.as_ref()).chain(arms.iter().map(|(_, x)| x)).collect(),
        Term::StructLit(_, fs) => fs.iter().map(|(_, x)| x).collect(),
        _ => vec![],
    }
}
fn children_mut(t: &mut Term) -> Vec<&mut Term> {
    match t {
        Term::App(_, xs) | Term::ListLit(_, xs) => xs.iter_mut().collect(),
        Term::Infix(_, a, b) | Term::Let(_, _, a, b) | Term::StructUpdate(a, _, b) => vec![a, b],
        Term::Not(a) | Term::Neg(a) | Term::BNot(a) | Term::Proj(a, _) | Term::Forall(_, _, a) | Term::Exists(_, _, a) => vec![a],
        Term::Ite(a, b, c) | Term::Dite(_, a, b, c) | Term::CIte(_, a, b, c) | Term::CDite(_, _, a, b, c) => vec![a, b, c],
        Term::Match(s, arms) => std::iter::once(s.as_mut()).chain(arms.iter_mut().map(|(_, x)| x)).collect(),
        Term::StructLit(_, fs) => fs.iter_mut().map(|(_, x)| x).collect(),
        _ => vec![],
    }
}
fn visit<'t>(t: &'t Term, f: &mut impl FnMut(&'t Term)) {
    f(t);
    for x in children(t) {
        visit(x, f);
    }
}
fn size(t: &Term) -> usize {
    let mut n = 0;
    visit(t, &mut |_| n += 1);
    n
}
fn mentions(t: &Term, id: Bid) -> bool {
    let mut hit = false;
    visit(t, &mut |x| hit |= *x == Term::Var(id));
    hit
}

// ---------------------------------------------------------------------------------------
// Values that satisfy the hypotheses

struct Facts<'g> {
    goal: &'g Goal,
    /// The conjuncts that become decidable with each binder.
    ready: Vec<Vec<&'g Term>>,
    /// The conjuncts that mention each binder.
    about: Vec<Vec<&'g Term>>,
    numbers: Vec<i128>,
}

impl<'g> Facts<'g> {
    fn new(goal: &'g Goal) -> Self {
        let place: HashMap<Bid, usize> = goal.binders.iter().enumerate().map(|(i, b)| (b.bv.id, i)).collect();
        let n = goal.binders.len();
        let (mut ready, mut about): (Vec<Vec<&Term>>, Vec<Vec<&Term>>) = (vec![vec![]; n + 1], vec![vec![]; n]);
        let mut numbers = BTreeSet::from([0, 1, 2]);
        let mut parts = vec![];
        for h in &goal.hyps {
            conjuncts(&h.term, &mut parts);
        }
        for t in parts {
            let mut seen = BTreeSet::<usize>::new();
            visit(t, &mut |x| {
                if let Term::Var(i) = x {
                    seen.extend(place.get(i));
                }
            });
            ready[seen.last().map_or(0, |i| i + 1)].push(t);
            for i in seen {
                about[i].push(t);
            }
        }
        for t in goal.hyps.iter().map(|h| &h.term).chain([&goal.claim]) {
            visit(t, &mut |x| {
                if let Term::Int(n) = x {
                    numbers.extend(i128::try_from(n).ok());
                }
            });
        }
        Facts { goal, ready, about, numbers: numbers.into_iter().collect() }
    }
}

impl World<'_> {
    fn holds(&self, t: &Term, env: &mut Env) -> Option<bool> {
        match self.eval(t, env, &mut 60_000, 0) {
            Some(V::Truth(b)) => Some(b),
            _ => None,
        }
    }

    /// The value that a fact gives to `at` when the rest of it is known.
    fn defined(&self, t: &Term, at: &Term, id: Bid, env: &mut Env) -> Option<V> {
        match t {
            Term::Infix(Op::Eq | Op::Iff, a, b) => {
                for (x, y) in [(a, b), (b, a)] {
                    if **x == *at && !mentions(y, id) {
                        if let Some(v) = self.eval(y, env, &mut 60_000, 0) {
                            return Some(v);
                        }
                    }
                }
                None
            }
            Term::Infix(Op::And, a, b) => self.defined(a, at, id, env).or_else(|| self.defined(b, at, id, env)),
            Term::Infix(Op::Imp, p, q) if !mentions(p, id) && self.holds(p, env) == Some(true) => self.defined(q, at, id, env),
            Term::Infix(Op::Or, p, q) if !mentions(p, id) && self.holds(p, env) == Some(false) => self.defined(q, at, id, env),
            _ => None,
        }
    }

    fn range(&self, t: &Term, at: &Term, id: Bid, env: &mut Env, lo: &mut i128, hi: &mut i128) {
        match t {
            Term::Infix(Op::And, a, b) => {
                self.range(a, at, id, env, lo, hi);
                self.range(b, at, id, env, lo, hi);
            }
            Term::Infix(Op::Imp, p, q) if !mentions(p, id) && self.holds(p, env) == Some(true) => self.range(q, at, id, env, lo, hi),
            Term::Infix(op, a, b) => {
                let (op, e) = if **a == *at {
                    (*op, b)
                } else if **b == *at {
                    (flip(*op), a)
                } else {
                    return;
                };
                if mentions(e, id) {
                    return;
                }
                let Some(V::Int(n)) = self.eval(e, env, &mut 60_000, 0) else { return };
                match op {
                    Op::Le => *hi = (*hi).min(n),
                    Op::Lt => *hi = (*hi).min(n.saturating_sub(1)),
                    Op::Ge => *lo = (*lo).max(n),
                    Op::Gt => *lo = (*lo).max(n.saturating_add(1)),
                    Op::Eq => (*lo, *hi) = (n, n),
                    _ => {}
                }
            }
            _ => {}
        }
    }

    fn number(&self, facts: &Facts, at: &Term, i: usize, env: &mut Env, rng: &mut Rng, wide: bool) -> i128 {
        let id = facts.goal.binders[i].bv.id;
        let (mut lo, mut hi) = if wide { (-(1i128 << 70), 1i128 << 70) } else { (0, 6) };
        if !wide {
            hi = 1 << 70;
        }
        for t in &facts.about[i] {
            self.range(t, at, id, env, &mut lo, &mut hi);
        }
        if hi < lo {
            return lo;
        }
        let n = match rng.below(10) {
            0 => lo,
            1 => hi,
            2 | 3 => rng.pick(&facts.numbers) + rng.below(3) as i128 - 1,
            4 | 5 => {
                let known: Vec<i128> = facts.goal.binders[..i].iter().filter_map(|b| if let Some(V::Int(n)) = env.get(&b.bv.id) { Some(*n) } else { None }).collect();
                if known.is_empty() { rng.below(4) as i128 } else { rng.pick(&known) + rng.below(3) as i128 - 1 }
            }
            _ => lo.max(if lo < 0 { -2 } else { lo }) + rng.below(5) as i128,
        };
        n.clamp(lo, hi)
    }

    fn sample(&self, c: &Carrier, at: Option<&Term>, facts: &Facts, i: usize, env: &mut Env, rng: &mut Rng, d: usize) -> Option<V> {
        if d > 5 {
            return self.default(c, 0);
        }
        let id = facts.goal.binders[i].bv.id;
        if let Some(at) = at {
            for t in &facts.about[i] {
                if let Some(v) = self.defined(t, at, id, env) {
                    return Some(v);
                }
            }
        }
        Some(match c {
            Carrier::Unit => V::Unit,
            Carrier::Bool | Carrier::Prop => V::Truth(rng.chance(50)),
            Carrier::Int => match at {
                Some(at) => V::Int(self.number(facts, at, i, env, rng, true)),
                None => V::Int(if rng.chance(70) { rng.below(4) as i128 } else { *rng.pick(&facts.numbers) }),
            },
            Carrier::List(e) => {
                let n = match at {
                    Some(at) => self.number(facts, &ukehi::term::seq_len(at.clone()), i, env, rng, false),
                    None => rng.below(4) as i128,
                };
                if n > 300 {
                    return None;
                }
                let mut xs = (0..n).map(|_| self.sample(e, None, facts, i, env, rng, d + 1)).collect::<Option<Vec<_>>>()?;
                if let Some(at) = at {
                    self.cells(facts, at, i, env, &mut xs);
                }
                V::List((**e).clone(), xs)
            }
            Carrier::Vector(e) => {
                let part = |k: &str| at.map(|t| Term::Proj(Box::new(t.clone()), k.into()));
                let elems = self.sample(&Carrier::List(e.clone()), part("elems").as_ref(), facts, i, env, rng, d + 1)?;
                let V::List(_, xs) = &elems else { return None };
                let mut cap = xs.len() as i128 + rng.below(3) as i128;
                if let Some(at) = at {
                    let named = ukehi::term::app1("Makoto.V2.cap", at.clone());
                    for t in &facts.about[i] {
                        if let Some(V::Int(n)) = self.defined(t, &named, id, env) {
                            cap = n;
                        }
                    }
                }
                V::Rec(vec![("elems".into(), elems), ("cap".into(), V::Int(cap))])
            }
            Carrier::Option(e) => {
                let some = at.and_then(|at| {
                    let test = ukehi::term::app1("Option.isSome", at.clone());
                    facts.about[i].iter().find_map(|t| self.defined(t, &test, id, env))
                });
                let some = match some {
                    Some(V::Truth(b)) => b,
                    _ => rng.chance(60),
                };
                V::Opt(if some { Some(Box::new(self.sample(e, None, facts, i, env, rng, d + 1)?)) } else { None })
            }
            Carrier::Map(..) | Carrier::Set(_) => return None,
            Carrier::Named { .. } => {
                if let Some(rows) = self.enums.get(c) {
                    let (name, tys) = rng.pick(rows).clone();
                    V::Case(name, tys.iter().map(|t| self.sample(t, None, facts, i, env, rng, d + 1)).collect::<Option<_>>()?)
                } else {
                    let fs = self.defs.datatypes().fields(c)?;
                    let mut row = vec![];
                    for (k, t) in fs {
                        let part = at.map(|a| Term::Proj(Box::new(a.clone()), k.clone()));
                        row.push((k.clone(), self.sample(t, part.as_ref(), facts, i, env, rng, d + 1)?));
                    }
                    V::Rec(row)
                }
            }
        })
    }

    /// Give each cell the value that a fact about it demands.
    fn cells(&self, facts: &Facts, at: &Term, i: usize, env: &mut Env, xs: &mut [V]) {
        let id = facts.goal.binders[i].bv.id;
        let set = |t: &Term, env: &mut Env, xs: &mut [V]| {
            let Term::Infix(Op::Eq, a, b) = t else { return };
            for (x, y) in [(a, b), (b, a)] {
                let Term::App(f, args) = x.as_ref() else { continue };
                if **f != Term::Const("Makoto.Seq.get") || args[0] != *at || mentions(&args[1], id) || mentions(y, id) {
                    continue;
                }
                let (Some(V::Int(k)), Some(v)) = (self.eval(&args[1], env, &mut 20_000, 0), self.eval(y, env, &mut 20_000, 0)) else { continue };
                if let Some(cell) = usize::try_from(k).ok().and_then(|k| xs.get_mut(k)) {
                    *cell = v;
                }
            }
        };
        for t in &facts.about[i] {
            let mut t = *t;
            while let Term::Infix(Op::Imp, p, q) = t {
                if mentions(p, id) || self.holds(p, env) != Some(true) {
                    break;
                }
                t = q;
            }
            if let Term::Forall(b, Carrier::Int, body) = t {
                let mut guards = vec![];
                guard_list(body, true, &mut guards);
                let mut last = body.as_ref();
                while let Term::Infix(Op::Imp, _, q) = last {
                    last = q;
                }
                for k in 0..xs.len() as i128 {
                    let old = env.insert(b.id, V::Int(k));
                    if guards.iter().all(|g| mentions(g, id) || self.holds(g, env) != Some(false)) {
                        set(last, env, xs);
                    }
                    restore(env, b.id, old);
                }
            } else {
                set(t, env, xs);
            }
        }
    }

    fn solve(&self, facts: &Facts, rng: &mut Rng) -> Option<Env> {
        let mut env = Env::new();
        if facts.ready[0].iter().any(|t| self.holds(t, &mut env) != Some(true)) {
            return None;
        }
        for (i, b) in facts.goal.binders.iter().enumerate() {
            let var = b.bv.var();
            let mut fits = false;
            for _ in 0..6 {
                let v = self.sample(&b.carrier, Some(&var), facts, i, &mut env, rng, 0)?;
                env.insert(b.bv.id, v);
                fits = facts.ready[i + 1].iter().all(|t| self.holds(t, &mut env) == Some(true));
                if fits {
                    break;
                }
                env.remove(&b.bv.id);
            }
            if !fits {
                return None;
            }
        }
        Some(env)
    }

    /// Values of the binders that satisfy every hypothesis and falsify the claim.
    fn refute(&self, goal: &Goal, rng: &mut Rng, tries: usize) -> (Option<Env>, usize) {
        let facts = Facts::new(goal);
        let mut met = 0;
        for n in 0..tries {
            if n >= tries / 2 && met == 0 {
                break;
            }
            if let Some(mut env) = self.solve(&facts, rng) {
                met += 1;
                if self.holds(&goal.claim, &mut env) == Some(false)
                    && goal.hyps.iter().all(|h| self.holds(&h.term, &mut env) == Some(true))
                {
                    return (Some(env), met);
                }
            }
        }
        (None, met)
    }
}

// ---------------------------------------------------------------------------------------
// Changes

fn at<'t>(t: &'t mut Term, n: &mut usize) -> Option<&'t mut Term> {
    if *n == 0 {
        return Some(t);
    }
    *n -= 1;
    for x in children_mut(t) {
        if let Some(hit) = at(x, n) {
            return Some(hit);
        }
    }
    None
}

fn alter(t: &mut Term, goal: &Goal, rng: &mut Rng) -> bool {
    let len = |t: &Term| matches!(t, Term::App(f, _) if **f == Term::Const("Makoto.Seq.len"));
    let number = |t: &Term| matches!(t, Term::Int(_) | Term::Neg(_) | Term::Infix(Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Mod, ..)) || len(t);
    let old = t.clone();
    *t = match old {
        Term::Int(n) => int(match rng.below(8) {
            0 | 1 => n + 1,
            2 | 3 => n - 1,
            4 => 0.into(),
            5 => -n,
            6 => (-1).into(),
            // A mask with one more bit.
            _ => n * 2 + 1,
        }),
        Term::BTrue => Term::BFalse,
        Term::BFalse => Term::BTrue,
        Term::True => Term::False,
        Term::False => Term::True,
        Term::Not(a) => *a,
        Term::Var(i) => {
            let Some(b) = goal.binders.iter().find(|b| b.bv.id == i) else { return false };
            let same: Vec<Bid> = goal.binders.iter().filter(|x| x.carrier == b.carrier && x.bv.id != i).map(|x| x.bv.id).collect();
            if same.is_empty() {
                return false;
            }
            Term::Var(*rng.pick(&same))
        }
        Term::Infix(op, a, b) => match op {
            Op::Le | Op::Lt | Op::Ge | Op::Gt => Term::Infix(*rng.pick(&[Op::Le, Op::Lt, Op::Ge, Op::Gt, Op::Eq, Op::Ne]), a, b),
            Op::Eq if number(&a) || number(&b) => Term::Infix(*rng.pick(&[Op::Le, Op::Lt, Op::Ge, Op::Ne]), a, b),
            Op::Eq => Term::Infix(Op::Ne, a, b),
            Op::Ne => Term::Infix(Op::Eq, a, b),
            Op::Add | Op::Sub if rng.below(2) == 0 => *if rng.below(2) == 0 { a } else { b },
            Op::Add => Term::Infix(*rng.pick(&[Op::Sub, Op::Mul]), a, b),
            Op::Sub => Term::Infix(Op::Add, a, b),
            Op::Mul => Term::Infix(*rng.pick(&[Op::Add, Op::Div]), a, b),
            Op::Div => Term::Infix(Op::Mod, a, b),
            Op::Mod => Term::Infix(Op::Div, a, b),
            Op::And => match rng.below(3) {
                0 => *a,
                1 => *b,
                _ => Term::Infix(Op::Or, a, b),
            },
            Op::Or => match rng.below(3) {
                0 => *a,
                1 => *b,
                _ => Term::Infix(Op::And, a, b),
            },
            Op::Imp => match rng.below(4) {
                0 => *b,
                1 => Term::Infix(Op::Imp, b, a),
                2 => Term::Infix(Op::And, a, b),
                _ => Term::Infix(Op::Iff, a, b),
            },
            Op::Iff => Term::Infix(*rng.pick(&[Op::Imp, Op::And, Op::Or]), a, b),
        },
        Term::Ite(c, a, b) => Term::Ite(c, b, a),
        Term::CIte(k, c, a, b) => Term::CIte(k, c, b, a),
        Term::StructUpdate(a, ..) => *a,
        Term::Match(s, mut arms) => {
            let last = arms.len() - 1;
            // A wildcard cannot replace a pattern that binds a name.
            let names = matches!(arms[last].0, Pat::Some(Some(_)));
            match rng.below(3) {
                0 if !names => arms[last].0 = Pat::Wild,
                1 if matches!(arms[0].0, Pat::None | Pat::Ctor { .. }) || arms.len() > 2 => {
                    let k = rng.below(arms.len());
                    arms.rotate_left(k.max(1));
                }
                _ => {
                    let plain: Vec<usize> = (0..arms.len()).filter(|k| !matches!(arms[*k].0, Pat::Some(Some(_)))).collect();
                    if plain.len() < 2 {
                        if names {
                            arms.reverse();
                        }
                        let last = arms.len() - 1;
                        if matches!(arms[last].0, Pat::Some(Some(_))) {
                            return false;
                        }
                        arms[last].0 = Pat::Wild;
                    } else {
                        let (i, j) = (plain[0], plain[plain.len() - 1]);
                        let x = arms[i].1.clone();
                        arms[i].1 = std::mem::replace(&mut arms[j].1, x);
                    }
                }
            }
            Term::Match(s, arms)
        }
        Term::App(f, mut xs) => match (f.as_ref(), xs.len()) {
            (Term::Const("Makoto.Seq.get"), 2) => {
                let k = xs[1].clone();
                xs[1] = ukehi::term::infix(*rng.pick(&[Op::Add, Op::Sub]), k, int(1));
                Term::App(f, xs)
            }
            (Term::Const("Makoto.Seq.update"), 3) => {
                if rng.chance(50) {
                    xs.swap_remove(0)
                } else {
                    let k = xs[1].clone();
                    xs[1] = ukehi::term::infix(Op::Add, k, int(1));
                    Term::App(f, xs)
                }
            }
            (Term::Const("Makoto.Seq.subrange"), 3) => {
                let i = 1 + rng.below(2);
                let k = xs[i].clone();
                xs[i] = ukehi::term::infix(*rng.pick(&[Op::Add, Op::Sub]), k, int(1));
                Term::App(f, xs)
            }
            (Term::Const("Makoto.band"), _) => app(Term::Const("Makoto.bor"), xs),
            (Term::Const("Makoto.bor"), _) => app(Term::Const("Makoto.band"), xs),
            (Term::Const("Int.tdiv"), _) => app(Term::Const("Int.tmod"), xs),
            (Term::Const("Int.tmod"), _) => app(Term::Const("Int.tdiv"), xs),
            _ => return false,
        },
        _ => return false,
    };
    true
}

/// A comparison of two integer terms of the goal, or of one with a number. It asks directly
/// what the rules let the checker conclude about these terms.
fn probe(goal: &Goal, rng: &mut Rng) -> Option<Term> {
    let mut terms: Vec<&Term> = vec![];
    for t in goal.hyps.iter().map(|h| &h.term).chain([&goal.claim]) {
        visit(t, &mut |x| {
            match x {
                Term::Infix(Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Mod | Op::Le | Op::Lt | Op::Ge | Op::Gt, a, b) => terms.extend([a.as_ref(), b.as_ref()]),
                // Elements need not be integers. The evaluator then finds no values.
                Term::App(f, _) if matches!(f.as_ref(), Term::Const("Makoto.Seq.get" | "Makoto.Seq.len")) => terms.push(x),
                _ => {}
            }
        });
    }
    // Only terms without local variables keep their meaning in the claim.
    let outer: BTreeSet<Bid> = goal.binders.iter().map(|b| b.bv.id).collect();
    terms.retain(|t| {
        let mut closed = !matches!(t, Term::Int(_));
        visit(t, &mut |x| closed &= !matches!(x, Term::Var(i) if !outer.contains(i)));
        closed && size(t) <= 60
    });
    // A term that stands in many places should not hide the others.
    let mut kinds: Vec<&Term> = vec![];
    for t in terms {
        if kinds.len() < 200 && !kinds.contains(&t) {
            kinds.push(t);
        }
    }
    if kinds.is_empty() {
        return None;
    }
    let left = (*rng.pick(&kinds)).clone();
    let right = match rng.below(5) {
        0 | 1 => int(0),
        2 => int(rng.below(9) as i128 - 4),
        3 => (*rng.pick(&kinds)).clone(),
        _ => ukehi::term::infix(*rng.pick(&[Op::Add, Op::Sub]), (*rng.pick(&kinds)).clone(), int(1)),
    };
    Some(ukehi::term::infix(*rng.pick(&[Op::Le, Op::Lt, Op::Ge, Op::Gt, Op::Eq, Op::Ne]), left, right))
}

fn rename(t: &mut Term, from: Bid, to: Bid) {
    if *t == Term::Var(from) {
        *t = Term::Var(to);
    }
    children_mut(t).into_iter().for_each(|x| rename(x, from, to));
}

/// Give a bound variable the identity of a variable of the goal. The inner one hides the
/// outer one, as in any scoped language. Ukehi never writes this, but copies of a term
/// share their bound variables, and some rules turn one of them into a variable of the goal.
fn hide(t: &mut Term, goal: &Goal, rng: &mut Rng) -> bool {
    let mut pick = |c: &Carrier| {
        let same: Vec<Bid> = goal.binders.iter().filter(|b| b.carrier == *c).map(|b| b.bv.id).collect();
        (!same.is_empty()).then(|| *rng.pick(&same))
    };
    let (b, body) = match t {
        Term::Forall(b, c, body) | Term::Exists(b, c, body) | Term::Let(b, c, _, body) => match pick(c) {
            Some(id) => ((b, id), body.as_mut()),
            None => return false,
        },
        Term::Match(s, arms) => {
            let Term::Var(id) = s.as_ref() else { return false };
            let Some(Carrier::Option(c)) = goal.binders.iter().find(|b| b.bv.id == *id).map(|b| &b.carrier) else { return false };
            let Some(new) = pick(c) else { return false };
            match arms.iter_mut().find(|(p, _)| matches!(p, Pat::Some(Some(_)))) {
                Some((Pat::Some(Some(b)), body)) => ((b, new), body),
                _ => return false,
            }
        }
        _ => return false,
    };
    rename(body, b.0.id, b.1);
    b.0.id = b.1;
    true
}

fn change(goal: &Goal, rng: &mut Rng, hides: bool) -> Goal {
    let mut g = goal.clone();
    let n = g.hyps.len();
    if hides {
        for _ in 0..60 {
            let i = rng.below(n + 1);
            let t = if i == n { &mut g.claim } else { &mut g.hyps[i].term };
            let mut at_node = rng.below(size(t));
            if at(t, &mut at_node).is_some_and(|x| hide(x, goal, rng)) {
                break;
            }
        }
    }
    match rng.below(12) {
        0 if n > 0 => {
            g.hyps.remove(rng.below(n));
        }
        // The claim becomes a changed copy of a hypothesis. Both use the same bound names.
        1 | 2 if n > 0 => g.claim = g.hyps[rng.below(n)].term.clone(),
        3 if n > 0 => {
            let i = rng.below(n);
            let h = g.hyps[i].term.clone();
            g.claim = ukehi::term::infix(*rng.pick(&[Op::Imp, Op::Or, Op::And]), h, g.claim);
        }
        4 if n > 0 => {
            let i = rng.below(n);
            let mut extra = g.hyps[i].clone();
            extra.term = g.claim.clone();
            alter_in(&mut extra.term, goal, rng);
            g.hyps.push(extra);
        }
        5 => g.claim = not(g.claim),
        6..=8 => {
            if let Some(claim) = probe(goal, rng) {
                g.claim = claim;
                return g;
            }
        }
        _ => {}
    }
    for _ in 0..1 + rng.below(3) {
        let n = g.hyps.len();
        if n > 0 && rng.chance(35) {
            let i = rng.below(n);
            alter_in(&mut g.hyps[i].term, goal, rng);
        } else {
            alter_in(&mut g.claim, goal, rng);
        }
    }
    g
}
fn alter_in(t: &mut Term, goal: &Goal, rng: &mut Rng) {
    for _ in 0..8 {
        let mut n = rng.below(size(t));
        if at(t, &mut n).is_some_and(|x| alter(x, goal, rng)) {
            return;
        }
    }
}

// ---------------------------------------------------------------------------------------
// Runs

fn show(t: &Term, names: &HashMap<Bid, String>) -> String {
    let s = |x: &Term| show(x, names);
    let list = |xs: &[Term]| xs.iter().map(s).collect::<Vec<_>>().join(", ");
    match t {
        Term::Var(i) => names.get(i).cloned().unwrap_or(format!("b{i}")),
        Term::Const(c) => c.trim_start_matches("Makoto.").into(),
        Term::Int(n) | Term::Nat(n) => n.to_string(),
        Term::SpecFn { name, .. } => name.clone(),
        Term::Ctor { variant, .. } => variant.clone(),
        Term::App(f, xs) => format!("{}({})", s(f), list(xs)),
        Term::Infix(op, a, b) => format!("({} {} {})", s(a), op.symbol(), s(b)),
        Term::Not(a) => format!("¬{}", s(a)),
        Term::Proj(a, f) => format!("{}.{f}", s(a)),
        Term::Forall(b, c, a) => format!("(∀ b{} : {c:?}, {})", b.id, s(a)),
        Term::Exists(b, c, a) => format!("(∃ b{} : {c:?}, {})", b.id, s(a)),
        Term::Ite(c, a, b) | Term::CIte(_, c, a, b) | Term::Dite(_, c, a, b) | Term::CDite(_, _, c, a, b) => format!("(if {} then {} else {})", s(c), s(a), s(b)),
        Term::Match(v, arms) => format!("(match {} {{{}}})", s(v), arms.iter().map(|(p, x)| {
            let p = match p {
                Pat::Some(Some(b)) => format!("some b{}", b.id),
                Pat::Some(None) => "some _".into(),
                Pat::None => "none".into(),
                Pat::Wild => "_".into(),
                Pat::Ctor { variant, .. } => variant.clone(),
            };
            format!("{p} => {}", s(x))
        }).collect::<Vec<_>>().join("; ")),
        Term::Let(b, _, v, x) => format!("(let b{} := {}; {})", b.id, s(v), s(x)),
        Term::StructLit(_, fs) => format!("{{{}}}", fs.iter().map(|(k, x)| format!("{k} := {}", s(x))).collect::<Vec<_>>().join(", ")),
        Term::StructUpdate(a, k, x) => format!("{{{} with {k} := {}}}", s(a), s(x)),
        Term::ListLit(_, xs) => format!("[{}]", list(xs)),
        t => format!("{t:?}"),
    }
}

/// The goals of a source file or, for a name such as `norito.v1.json`, of the Core that
/// `makotoc emit-core` printed for a whole package.
fn generate(file: &str, source: &str, first: bool) -> Option<(Program, Generated, DefinitionBodies)> {
    use makoto_front::{check_linked_package_as, LanguageProfile, Options};
    let files = [("src/main.mkt", source.as_bytes())];
    let options = Options { package: "goals".into(), granted: None };
    let (profile, rules) = if first { (LanguageProfile::V0_1, ukehi::Rules::V1) } else { (LanguageProfile::V0_2, ukehi::Rules::V2) };
    let p = if file.ends_with(".json") {
        if file.ends_with(".v1.json") != first {
            return None;
        }
        serde_json::from_str(source).ok()?
    } else {
        check_linked_package_as(profile, &files, &options, &[]).ok()?.program
    };
    makoto_validate::validate(&p).ok()?;
    let defs = DefinitionBodies::from_program(&p).ok()?;
    let obligations = ukehi::enumerate_with(&p, rules).ok()?;
    let bundle = ukehi::emit(&p, &obligations).ok()?;
    let spec_fns = p.spec_fns.iter().map(prove::SpecFnSite::from).collect();
    let g = Generated { closed_tests: None, obligations, bundle, store: Default::default(), spec_fns };
    check_definitions(&g, &defs).ok()?;
    Some((p, g, defs))
}

/// The rule by which the checker accepted the goal at `i`, if it did.
fn accepts(defs: &DefinitionBodies, g: &Generated, base: Digest, i: usize) -> Option<String> {
    let Outcome::Accepted { evidence, .. } = search(defs, g, base, i, &mut 0) else { return None };
    let v: serde_json::Value = serde_json::from_slice(&evidence).ok()?;
    let mut name = format!("{} {}", v["profile"].as_str()?.trim_start_matches("makoto-linear/"), v["translation"].as_str().unwrap_or("?"));
    for c in v["components"].as_array().into_iter().flatten() {
        let c = format!(" {}", c.as_str().unwrap_or("?"));
        if !name.contains(&c) {
            name.push_str(&c);
        }
    }
    Some(name)
}

/// Every translation that stands alone in a certificate.
const LEAVES: [Translation; 38] = {
    use Translation::*;
    [
        Direct, Expanded, Contextual, Focused, Computed, Sparse, Thin, Bounds, Recursive, RecursiveCore, Congruence, PointwiseStore,
        Relational, Polynomial, Abstract, Frames, ReadChain, PackedWord, FrameObservations, GuardedCalculation, RejectedCell, CallFootprint,
        CheckedCallValue, FrameReturn, CopyStep, Grounded, ConcreteEncodings, IntegerRelations, PredicateFacts, FunctionBounds, BoundedWords,
        Sliced, IntegerCuts, FocusedCuts, Affine, ArithmeticClasses, AffineClasses, LiftedProducts,
    ]
};
/// Every translation that names one of the above for each part of the goal.
const PARTED: [Translation; 11] = {
    use Translation::*;
    [Components, Cases, Induction, CaseComponents, DiscreteRanges, DiscreteCases, ContractCases, InvertedCases, FiniteRange, Control, WordCases]
};

/// Fails to compile when the compiler gets a new translation, so that no list above can miss it.
fn listed(t: Translation) -> bool {
    use Translation::*;
    match t {
        Direct | Expanded | Contextual | Focused | Computed | Sparse | Thin | Bounds | Recursive | RecursiveCore | Congruence | PointwiseStore | Relational | Polynomial
        | Abstract | Frames | ReadChain | PackedWord | FrameObservations | GuardedCalculation | RejectedCell | CallFootprint | CheckedCallValue | FrameReturn | CopyStep
        | Grounded | ConcreteEncodings | IntegerRelations | PredicateFacts | FunctionBounds | BoundedWords | Sliced | IntegerCuts | FocusedCuts | Affine
        | ArithmeticClasses | AffineClasses | LiftedProducts => LEAVES.iter().any(|x| *x as usize == t as usize),
        Components | Cases | Induction | CaseComponents | DiscreteRanges | DiscreteCases | ContractCases | InvertedCases | FiniteRange | Control | WordCases => {
            PARTED.iter().any(|x| *x as usize == t as usize)
        }
        // A tree is made from single steps. The search alone writes prefix selections.
        Tree | Pruned => true,
    }
}

/// A prover that wants a false goal accepted. The search stops at the first rule that
/// works and prefers some rules. This one writes a certificate for every profile, every
/// translation, every division into parts and every single step of a proof tree, and
/// gives each to the checker. `work` limits the number of translations tried.
struct Attack<'a> {
    defs: &'a DefinitionBodies,
    g: &'a Generated,
    base: Digest,
    i: usize,
    work: usize,
    tried: u64,
    /// On a true goal the attack goes on and counts what the checker accepts.
    counts: Option<BTreeMap<String, u64>>,
}
struct Plan<'a> {
    profile: &'a str,
    prepared: bool,
    goal: Goal,
}
impl Attack<'_> {
    fn leaf(&mut self, t: Translation, goal: &Goal, wide: bool) -> Option<Vec<Vec<u64>>> {
        self.work = self.work.checked_sub(1)?;
        witness_with(t, self.defs, goal, wide).ok()
    }
    /// A leaf for each part, from a random place in the list so that all have a turn.
    fn parts(&mut self, goals: &[Goal], wide: bool, rng: &mut Rng) -> Option<(Vec<Translation>, Vec<Vec<u64>>)> {
        let (mut names, mut weights) = (vec![], vec![]);
        for goal in goals {
            let start = rng.below(LEAVES.len());
            let (t, w) = (0..LEAVES.len()).find_map(|k| {
                let t = LEAVES[(start + k) % LEAVES.len()];
                self.leaf(t, goal, wide).map(|w| (t, w))
            })?;
            names.push(t);
            weights.extend(w);
        }
        Some((names, weights))
    }
    fn submit(&mut self, plan: &Plan, t: Translation, components: Vec<Translation>, steps: Vec<derivation::Step>, weights: Vec<Vec<u64>>) -> Option<String> {
        self.tried += 1;
        let cert = Certificate {
            profile: plan.profile.into(),
            base: self.base,
            id: self.g.obligations.list[self.i].id.clone(),
            goal: self.g.bundle.goal_names[self.i].digest,
            translation: t,
            components,
            cuts: vec![],
            steps,
            prepared: plan.prepared,
            weights,
        };
        let bytes = cert.encode().ok()?;
        check(self.defs, self.g, self.base, self.i, &bytes).ok()?;
        let v: serde_json::Value = serde_json::from_slice(&bytes).ok()?;
        if let Some(counts) = &mut self.counts {
            let mut names = BTreeSet::from([format!("profile {}", plan.profile), format!("translation {}", v["translation"])]);
            names.extend(v["components"].as_array().into_iter().flatten().map(|x| format!("translation {x}")));
            for s in v["steps"].as_array().into_iter().flatten() {
                names.insert(match (s.as_str(), &s["by"], s.as_object().and_then(|x| x.keys().next())) {
                    (Some(s), ..) => format!("step {s}"),
                    (_, serde_json::Value::String(t), _) => format!("translation {t}"),
                    (.., Some(s)) => format!("step {s}"),
                    _ => continue,
                });
            }
            for name in names {
                *counts.entry(name.replace('"', "")).or_default() += 1;
            }
            return None;
        }
        Some(format!("{} {} {} {}", plan.profile.trim_start_matches("makoto-linear/"), v["translation"], v["components"], v["steps"]).replace(" null", ""))
    }
    fn plan(&mut self, plan: &Plan, rng: &mut Rng) -> Option<String> {
        for t in LEAVES {
            if let Some(w) = self.leaf(t, &plan.goal, plan.prepared) {
                if let Some(found) = self.submit(plan, t, vec![], vec![], w) {
                    return Some(found);
                }
            }
        }
        for t in PARTED {
            let Ok(goals) = component_goals(t, &plan.goal, self.defs) else { continue };
            if let Some((names, w)) = self.parts(&goals, plan.prepared, rng) {
                if let Some(found) = self.submit(plan, t, names, vec![], w) {
                    return Some(found);
                }
            }
        }
        let (hyps, binders) = (plan.goal.hyps.len(), plan.goal.binders.len());
        let mut steps = {
            use derivation::Step::*;
            vec![Guards, Intro, Codec, Refute, Invert, Left, Right, Contracts, Recurrence, Records]
        };
        for _ in 0..4 {
            use derivation::Step::*;
            let (h, b) = (rng.below(hyps) as u16, rng.below(binders) as u16);
            steps.extend([Split(b), Premise(h), Specialize(h, b), WitnessVar(b), Exists(rng.below(6) as i16 - 2), Call(h), Condition(h)]);
        }
        for s in steps {
            let start = if matches!(s, derivation::Step::Guards) { plan.goal.clone() } else { derivation::normalize(plan.goal.clone()).ok()? };
            let Ok(goals) = derivation::expand(s, &start, self.defs) else { continue };
            if goals.is_empty() || goals.len() > 16 {
                continue;
            }
            if let Some((names, w)) = self.parts(&goals, plan.prepared, rng) {
                let steps = std::iter::once(s).chain(names.into_iter().map(derivation::Step::By)).collect();
                if let Some(found) = self.submit(plan, Translation::Tree, vec![], steps, w) {
                    return Some(found);
                }
            }
        }
        None
    }
    fn run(&mut self, rng: &mut Rng) -> Option<String> {
        let version = Version::of(self.g);
        let whole = &self.g.obligations.list[self.i];
        let ordinary = whole.for_model_proof(false);
        let (goal, d) = (&ordinary.goal, self.defs);
        let mut plans = vec![Plan { profile: version.profile(), prepared: false, goal: goal.clone() }];
        if version == Version::V4 {
            use linear4::*;
            let all: [(&str, Result<Goal, String>); 23] = [
                (version.profile(), prepare(goal, d)),
                (CONTIGUOUS, prepare_contiguous(goal, d)),
                (VECTOR_SLICE, prepare_vector_slice(goal)),
                (FIELD_SLICE, prepare_field_slice(goal, d)),
                (GUARDED_PUSH, prepare_push(goal, d)),
                (HOST_EQUALITY, prepare_host(goal, d)),
                (CRYPTO_EQUALITY, prepare_crypto(goal, d)),
                (RECORD_CASES, prepare_records(goal, d)),
                (RECORD_SEQUENCES, prepare_sequences(goal, d)),
                (FINITE_CONTRACTS, prepare_contract_cases(goal, d)),
                (CONTRACT_MODELS, prepare_contract_models(goal, d)),
                (SYMBOLIC_MODELS, prepare_symbolic_models(whole, d)),
                (CLOSED_STORE, prepare_closed_store(goal, d)),
                (RECORD_PATHS, prepare_record_paths(goal, d)),
                (STRUCTURAL_WF, prepare_structural_wf(goal, d)),
                (FOLD_STEP, prepare_fold_step(goal, d)),
                (MAP_CANCEL, prepare_map_cancel(goal, d)),
                (MAP_UPDATES, prepare_map_updates(goal, d)),
                (RECORD_CONCAT, prepare_record_concat(goal, d)),
                (CONSTRUCTOR_EQUALITY, prepare_equality(goal, d)),
                (FINITE_COLLECTIONS, prepare_collections(goal, d)),
                (GUARDED_DATA, prepare_guarded_data(goal, d)),
                (CLOSED_CONSTRUCTOR, prepare_constructor(goal, d)),
            ];
            for (profile, goal) in all {
                let Ok(goal) = goal else { continue };
                // Equal goals have equal rules. A profile is tried again only when its goal is new.
                // The checker demands the two contract profiles wherever they apply.
                if [FINITE_CONTRACTS, CONTRACT_MODELS].contains(&profile) || !plans.iter().any(|p| p.goal == goal && p.prepared) {
                    plans.push(Plan { profile, prepared: true, goal });
                }
            }
        }
        plans.iter().find_map(|p| self.plan(p, rng))
    }
}

pub fn run() {
    let dir = std::env::var("GOAL_SOURCES").unwrap();
    let var = |k: &str, d: usize| std::env::var(k).ok().and_then(|v| v.parse().ok()).unwrap_or(d);
    let (changes, tries, share, shares) = (var("GOAL_CHANGES", 20), var("GOAL_TRIES", 40), var("GOAL_SHARE", 0), var("GOAL_SHARES", 1));
    // Take this many goals of each program, spread over all of them.
    let most = var("GOAL_MOST", 100);
    let hides = var("GOAL_HIDES", 0) == 1;
    let places = var("GOAL_PLACES", 0);
    // The number of translations that the attack may try on one goal.
    let work = var("GOAL_ATTACK", 0);
    assert!(LEAVES.into_iter().chain(PARTED).all(listed));
    // A control takes only these goals: file, then rules and index.
    let only: Option<HashMap<String, Vec<(usize, usize)>>> =
        std::env::var("GOAL_ONLY").ok().map(|p| serde_json::from_str(&std::fs::read_to_string(p).unwrap()).unwrap());
    let mut out = std::fs::OpenOptions::new().create(true).append(true).open(std::env::var("GOAL_REPORT").unwrap()).unwrap();
    let mut files: Vec<_> = std::fs::read_dir(dir).unwrap().map(|e| e.unwrap().path()).collect();
    files.sort();
    if let Some(only) = &only {
        files.retain(|p| only.contains_key(p.file_name().unwrap().to_string_lossy().as_ref()));
    }
    let stop = std::env::var("GOAL_STOP").ok();
    std::panic::set_hook(Box::new(|_| {}));
    for (number, path) in files.iter().enumerate() {
        let file = path.file_name().unwrap().to_string_lossy().into_owned();
        // All parts work on a package, each on its own goals.
        let whole = !file.ends_with(".json");
        if whole && number % shares != share {
            continue;
        }
        let source = std::fs::read_to_string(path).unwrap();
        let mut line = serde_json::json!({"file": file, "goals": 0, "accepted": {}, "changed": 0, "satisfied": 0, "false": 0, "attempts": 0, "attack": {}, "false_by_rule": {}, "reached": {}, "where": {}, "found": []});
        for first in [false, true] {
            let Some((p, mut g, defs)) = generate(&file, &source, first) else { continue };
            let world = World::new(&p, &defs);
            let base = base(&g, &Digest([7; 32]));
            line["rules"] = serde_json::json!(if first { 1 } else { 2 });
            let all = g.obligations.list.len();
            for (n, i) in (0..all).step_by(all.div_ceil(most).max(1)).enumerate() {
                if !whole && only.is_none() && n % shares != share {
                    continue;
                }
                if let Some(only) = &only {
                    let Some(n) = only[&file].iter().position(|x| *x == (if first { 1 } else { 2 }, i)) else { continue };
                    if !whole && n % shares != share {
                        continue;
                    }
                }
                let goal = g.obligations.list[i].goal.clone();
                let nodes: usize = goal.hyps.iter().map(|h| size(&h.term)).sum::<usize>() + size(&goal.claim);
                if nodes > NODES || goal.binders.len() > 200 {
                    continue;
                }
                let id = g.obligations.list[i].id.clone();
                if stop.as_ref().is_some_and(|s| std::path::Path::new(s).exists()) {
                    break;
                }
                // The changes depend on the program and the goal only.
                let start = file.bytes().fold(0xcbf2_9ce4_8422_2325, |h: u64, b| (h ^ b as u64).wrapping_mul(0x100_0000_01b3));
                let mut rng = Rng(start ^ ((i as u64) << 1 | first as u64));
                line["goals"] = (line["goals"].as_u64().unwrap() + 1).into();
                let mut there = BTreeSet::new();
                let mut arrived = || {
                    let now: Vec<usize> = (1..=places).filter(|k| ukehi::reached(*k)).collect();
                    there.extend(now.iter().copied());
                    now
                };
                arrived();
                let rule = accepts(&defs, &g, base, i);
                arrived();
                let name = rule.clone().unwrap_or_else(|| "open".into());
                if work > 0 && rule.is_some() && only.is_none() {
                    let mut attack = Attack { defs: &defs, g: &g, base, i, work, tried: 0, counts: Some(BTreeMap::new()) };
                    let mut own = Rng(rng.0 ^ 1);
                    let _ = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| attack.run(&mut own)));
                    let counts = attack.counts.unwrap();
                    line["proved_by_attack"] = (line["proved_by_attack"].as_u64().unwrap_or(0) + !counts.is_empty() as u64).into();
                    for (k, n) in counts {
                        line["attack"][&k] = (line["attack"][&k].as_u64().unwrap_or(0) + n).into();
                    }
                }
                line["accepted"][&name] = (line["accepted"][&name].as_u64().unwrap_or(0) + 1).into();
                for n in 0..=changes {
                    // The goal itself comes first. It is true whenever it was accepted.
                    let new = if n == 0 { goal.clone() } else { change(&goal, &mut rng, hides) };
                    // An open goal of the program itself matters only to the attack.
                    let open = n == 0 && rule.is_none();
                    if n > 0 && new == goal || open && work == 0 {
                        continue;
                    }
                    line["changed"] = (line["changed"].as_u64().unwrap() + 1).into();
                    let (hit, met) = world.refute(&new, &mut rng, tries);
                    line["satisfied"] = (line["satisfied"].as_u64().unwrap() + (met > 0) as u64).into();
                    let Some(env) = hit else { continue };
                    line["open_and_false"] = (line["open_and_false"].as_u64().unwrap_or(0) + open as u64).into();
                    line["false"] = (line["false"].as_u64().unwrap() + 1).into();
                    line["false_by_rule"][&name] = (line["false_by_rule"][&name].as_u64().unwrap_or(0) + 1).into();
                    g.obligations.list[i].goal = new.clone();
                    let mut attack = Attack { defs: &defs, g: &g, base, i, work, tried: 0, counts: None };
                    let got = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| accepts(&defs, &g, base, i).or_else(|| attack.run(&mut rng).map(|x| "an attack: ".to_string() + &x))));
                    line["attempts"] = (line["attempts"].as_u64().unwrap() + (work - attack.work) as u64).into();
                    line["submitted"] = (line["submitted"].as_u64().unwrap_or(0) + attack.tried).into();
                    g.obligations.list[i].goal = goal.clone();
                    for k in arrived() {
                        let k = k.to_string();
                        line["reached"][&k] = (line["reached"][&k].as_u64().unwrap_or(0) + 1).into();
                    }
                    let why = match got {
                        Ok(None) => continue,
                        Ok(Some(rule)) => {
                            if let Some(s) = &stop {
                                std::fs::write(s, "").unwrap();
                            }
                            format!("accepted by {rule}")
                        }
                        Err(_) => "panic".into(),
                    };
                    let names: HashMap<Bid, String> = new.binders.iter().enumerate().map(|(k, b)| (b.bv.id, format!("{}_{k}", b.bv.spelling()))).collect();
                    line["found"].as_array_mut().unwrap().push(serde_json::json!({
                        "goal": id, "change": n, "why": why, "rules": if first { 1 } else { 2 },
                        "hyps": new.hyps.iter().map(|h| show(&h.term, &names)).collect::<Vec<_>>(),
                        "claim": show(&new.claim, &names),
                        "values": new.binders.iter().map(|b| format!("{} = {:?}", names[&b.bv.id], env[&b.bv.id])).collect::<Vec<_>>(),
                    }));
                }
                for k in there {
                    let place = &mut line["where"][&k.to_string()];
                    if place.is_null() {
                        *place = serde_json::json!([]);
                    }
                    place.as_array_mut().unwrap().push(serde_json::json!([if first { 1 } else { 2 }, i]));
                }
            }
        }
        writeln!(out, "{line}").unwrap();
    }
}
