//! Closed rules-2 expressions. Evaluate the regenerated term with an empty
//! environment. A declaration call gets a fresh environment and its complete
//! guard (including the off-domain branch), even for recursive calls.
//!
//! Finite maps and sets are identified by their exact support. Ordered maps
//! give a single structural representation even after replacement or deletion.
//! No support, branch, type, substitution or intermediate value comes from a
//! certificate.
use super::{LIMIT, MAX_VISITS, R};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;
use ukehi::term::{Bid, Carrier as C, Op, Pat, Term as T};
use ukehi::{DefinitionBodies, Goal};

const MAX_DEPTH: usize = 96;
const MAX_WIDTH: usize = 128;
const MAX_SIZE: usize = 4096;
type Env = BTreeMap<Bid, V>;

// Single representation per value of a fixed carrier. In particular Bool
// and Prop are distinct, and vector capacity is part of record equality.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum V {
    Unit,
    Int(i128),
    Bool(bool),
    Prop(bool),
    List(C, Rc<[V]>),
    Opt(C, Option<Rc<V>>),
    Record(C, Rc<[(String, V)]>),
    Variant(C, usize, Rc<[V]>),
    Map(C, C, Rc<BTreeMap<V, V>>),
    Set(C, Rc<BTreeSet<V>>),
}

impl V {
    fn ty(&self) -> C {
        match self {
            Self::Unit => C::Unit,
            Self::Int(_) => C::Int,
            Self::Bool(_) => C::Bool,
            Self::Prop(_) => C::Prop,
            Self::List(c, _) => C::List(Box::new(c.clone())),
            Self::Opt(c, _) => C::Option(Box::new(c.clone())),
            Self::Record(c, _) | Self::Variant(c, ..) => c.clone(),
            Self::Map(k, v, _) => C::Map(Box::new(k.clone()), Box::new(v.clone())),
            Self::Set(c, _) => C::Set(Box::new(c.clone())),
        }
    }

    fn prop(&self) -> Option<bool> {
        if let Self::Prop(b) = self {
            Some(*b)
        } else {
            None
        }
    }

    // Count expanded values, including shared subtrees. A repeated element
    // or a cached argument does not permit an exponentially large comparison.
    fn charge(&self, room: &mut usize) -> Option<()> {
        *room = room.checked_sub(1)?;
        match self {
            Self::List(_, xs) | Self::Variant(_, _, xs) => {
                xs.iter().try_for_each(|v| v.charge(room))
            }
            Self::Record(_, fs) => fs.iter().try_for_each(|(_, v)| v.charge(room)),
            Self::Opt(_, Some(x)) => x.charge(room),
            Self::Map(_, _, m) => m.iter().try_for_each(|(k, v)| {
                k.charge(room)?;
                v.charge(room)
            }),
            Self::Set(_, s) => s.iter().try_for_each(|x| x.charge(room)),
            _ => Some(()),
        }
    }
}

fn binary(op: Op, a: V, b: V) -> Option<V> {
    use Op::*;
    use V::{Int, Prop};
    Some(match (op, a, b) {
        (Eq | Ne, a, b) if a.ty() == b.ty() => Prop((a == b) == (op == Eq)),
        (And, Prop(a), Prop(b)) => Prop(a && b),
        (Or, Prop(a), Prop(b)) => Prop(a || b),
        (Imp, Prop(a), Prop(b)) => Prop(!a || b),
        (Iff, Prop(a), Prop(b)) => Prop(a == b),
        (Le, Int(a), Int(b)) => Prop(a <= b),
        (Lt, Int(a), Int(b)) => Prop(a < b),
        (Ge, Int(a), Int(b)) => Prop(a >= b),
        (Gt, Int(a), Int(b)) => Prop(a > b),
        (Add, Int(a), Int(b)) => Int(a.checked_add(b)?),
        (Sub, Int(a), Int(b)) => Int(a.checked_sub(b)?),
        (Mul, Int(a), Int(b)) => Int(a.checked_mul(b)?),
        (Mod, Int(a), Int(b)) if b > 0 => Int(a.checked_rem_euclid(b)?),
        _ => return None,
    })
}

struct Eval<'a> {
    defs: &'a DefinitionBodies,
    fuel: usize,
    extended: bool,
}

impl Eval<'_> {
    fn call(&mut self, m: &str, f: &str, args: Vec<V>, d: usize) -> Option<V> {
        let (params, result, body) = self.defs.admitted_equation(m, f)?;
        if params.len() != args.len() {
            return None;
        }
        let mut env = Env::new();
        for ((id, c), v) in params.iter().zip(args) {
            if *c != v.ty() || env.insert(*id, v).is_some() {
                return None;
            }
        }
        let x = self.eval(body, &mut env, d)?;
        (x.ty() == *result).then_some(x)
    }

    fn scoped(&mut self, env: &mut Env, id: Bid, x: V, body: &T, d: usize) -> Option<V> {
        if env.contains_key(&id) {
            return None;
        }
        env.insert(id, x);
        let result = self.eval(body, env, d);
        env.remove(&id);
        result
    }

    // The guards must bind the precise quantified variables. The source of
    // each finite enumeration is evaluated *outside* those variables' scope.
    // No other spelling of an unbounded quantifier is accepted.
    fn forall(&mut self, id: Bid, c: &C, body: &T, env: &mut Env, d: usize) -> Option<bool> {
        if env.contains_key(&id) {
            return None;
        }
        if let T::Forall(v, vc, inner) = body {
            let T::Infix(Op::Imp, guard, predicate) = inner.as_ref() else {
                return None;
            };
            let T::Infix(Op::Eq, lhs, rhs) = guard.as_ref() else {
                return None;
            };
            let T::App(get, args) = lhs.as_ref() else {
                return None;
            };
            let [map, T::Var(key)] = args.as_slice() else {
                return None;
            };
            if **get != T::Const("Makoto.V2.Map.get")
                || *key != id
                || v.id == id
                || env.contains_key(&v.id)
                || **rhs != ukehi::term::app1("some", v.var())
            {
                return None;
            }
            let V::Map(k, t, entries) = self.eval(map, env, d)? else {
                return None;
            };
            if *c != k || *vc != t {
                return None;
            }
            for (key, value) in entries.iter() {
                env.insert(id, key.clone());
                let result = self.scoped(env, v.id, value.clone(), predicate, d);
                env.remove(&id);
                if !result?.prop()? {
                    return Some(false);
                }
            }
            return Some(true);
        }
        let T::Infix(Op::Imp, guard, rest) = body else {
            return None;
        };
        if let T::Infix(Op::Eq, lhs, rhs) = guard.as_ref() {
            if **rhs == ukehi::term::app1("some", T::Var(id)) {
                let V::Opt(t, x) = self.eval(lhs, env, d)? else {
                    return None;
                };
                if t != *c {
                    return None;
                }
                return match x {
                    Some(x) => self.scoped(env, id, (*x).clone(), rest, d)?.prop(),
                    None => Some(true),
                };
            }
            let T::App(h, args) = lhs.as_ref() else {
                return None;
            };
            let [s, T::Var(key)] = args.as_slice() else {
                return None;
            };
            if **h != T::Const("Makoto.V2.Set.contains") || *key != id || **rhs != T::BTrue {
                return None;
            }
            let V::Set(t, entries) = self.eval(s, env, d)? else {
                return None;
            };
            if t != *c {
                return None;
            }
            for x in entries.iter() {
                if !self.scoped(env, id, x.clone(), rest, d)?.prop()? {
                    return Some(false);
                }
            }
            return Some(true);
        }
        let (left, right, predicate) = match (guard.as_ref(), rest.as_ref()) {
            (T::Infix(Op::And, a, b), p) => (a.as_ref(), b.as_ref(), p),
            (a, T::Infix(Op::Imp, b, p)) => (a, b.as_ref(), p.as_ref()),
            _ => return None,
        };
        let (T::Infix(Op::Le, low, i), T::Infix(Op::Lt, j, high)) = (left, right) else {
            return None;
        };
        if *c != C::Int || **i != T::Var(id) || **j != T::Var(id) {
            return None;
        }
        let V::Int(lo) = self.eval(low, env, d)? else {
            return None;
        };
        let V::Int(hi) = self.eval(high, env, d)? else {
            return None;
        };
        if hi > lo && hi.abs_diff(lo) > MAX_WIDTH as u128 {
            return None;
        }
        for n in lo..hi {
            if !self.scoped(env, id, V::Int(n), predicate, d)?.prop()? {
                return Some(false);
            }
        }
        Some(true)
    }

    fn builtin(&mut self, f: &str, args: &[V], d: usize) -> Option<V> {
        use V::*;
        Some(match (f, args) {
            ("decide" | "Makoto.toBool", [Prop(b)]) => Bool(*b),
            ("Option.isSome", [Opt(_, x)]) => Bool(x.is_some()),
            ("some", [x]) => Opt(x.ty(), Some(Rc::new(x.clone()))),
            ("Makoto.Seq.len", [List(_, xs)]) => Int(xs.len() as i128),
            ("Makoto.Seq.get", [List(_, xs), Int(i)]) => xs.get(usize::try_from(*i).ok()?)?.clone(),
            ("Makoto.Seq.push", [List(c, xs), x]) if xs.len() < MAX_WIDTH && x.ty() == *c => {
                let mut ys = xs.to_vec();
                ys.push(x.clone());
                List(c.clone(), ys.into())
            }
            ("Makoto.V2.cap", [Record(C::Vector(_), fs)]) => {
                self.extended = true;
                fs.iter().find(|(k, _)| k == "cap")?.1.clone()
            }
            ("Makoto.V2.Map.insert", [Map(k, v, xs), key, value])
                if *k == key.ty() && *v == value.ty() =>
            {
                let mut m = (**xs).clone();
                m.insert(key.clone(), value.clone());
                if m.len() > MAX_WIDTH {
                    return None;
                }
                Map(k.clone(), v.clone(), Rc::new(m))
            }
            ("Makoto.V2.Map.remove", [Map(k, v, xs), key]) if *k == key.ty() => {
                let mut m = (**xs).clone();
                m.remove(key);
                Map(k.clone(), v.clone(), Rc::new(m))
            }
            ("Makoto.V2.Map.get", [Map(k, v, xs), key]) if *k == key.ty() => {
                Opt(v.clone(), xs.get(key).cloned().map(Rc::new))
            }
            ("Makoto.V2.Map.dom", [Map(k, _, xs)]) => {
                Set(k.clone(), Rc::new(xs.keys().cloned().collect()))
            }
            ("Makoto.V2.Set.insert" | "Makoto.V2.Set.remove", [Set(c, xs), key])
                if *c == key.ty() =>
            {
                let mut s = (**xs).clone();
                if f == "Makoto.V2.Set.insert" {
                    s.insert(key.clone());
                    if s.len() > MAX_WIDTH {
                        return None;
                    }
                } else {
                    s.remove(key);
                }
                Set(c.clone(), Rc::new(s))
            }
            ("Makoto.V2.Set.contains", [Set(c, xs), key]) if *c == key.ty() => {
                Bool(xs.contains(key))
            }
            ("Makoto.V2.Set.finite", [Set(..)]) => Prop(true),
            ("Makoto.V2.Set.len", [Set(_, xs)]) => Int(xs.len() as i128),
            (_, [x]) => {
                let (id, c, guard) = self.defs.datatypes().recursive_guard(f)?;
                if *c != x.ty() {
                    return None;
                }
                self.extended = true;
                Prop(
                    self.eval(guard, &mut Env::from([(id, x.clone())]), d)?
                        .prop()?,
                )
            }
            _ => return None,
        })
    }

    fn record(&mut self, c: &C, fs: &[(String, T)], env: &mut Env, d: usize) -> Option<V> {
        let fields;
        let decl = if let C::Vector(el) = c {
            self.extended = true;
            fields = [
                ("elems".to_owned(), C::List(el.clone())),
                ("cap".to_owned(), C::Int),
            ];
            fields.as_slice()
        } else {
            self.defs.datatypes().fields(c)?
        };
        if fs.len() != decl.len() || fs.len() > MAX_WIDTH {
            return None;
        }
        let mut values = Vec::with_capacity(fs.len());
        for (k, t) in decl {
            let (_, x) = fs.iter().find(|(name, _)| name == k)?;
            let v = self.eval(x, env, d)?;
            if v.ty() != *t {
                return None;
            }
            values.push((k.clone(), v));
        }
        Some(V::Record(c.clone(), values.into()))
    }

    fn apply(&mut self, term: &T, head: &T, args: &[T], env: &mut Env, d: usize) -> Option<V> {
        if args.len() > MAX_WIDTH {
            return None;
        }
        match (head, args) {
            (T::Const("@Makoto.V2.Map.empty"), [T::Type(k), T::Type(v)]) => {
                self.extended = true;
                return Some(V::Map(k.clone(), v.clone(), Rc::default()));
            }
            (T::Const("@Makoto.V2.Set.empty"), [T::Type(c)]) => {
                self.extended = true;
                return Some(V::Set(c.clone(), Rc::default()));
            }
            (T::Const(helper), [arg]) => {
                if let Some(x) = self.defs.datatypes().constructor_observation(helper, arg) {
                    return self.eval(&x, env, d);
                }
            }
            _ => {}
        }
        let values = args
            .iter()
            .map(|t| self.eval(t, env, d))
            .collect::<Option<Vec<_>>>()?;
        match head {
            T::Const(f) => self.builtin(f, &values, d),
            T::SpecFn { module, name } => self.call(module, name, values, d),
            T::Ctor { module, ty, .. } => {
                let c = C::Named {
                    module: module.clone(),
                    name: ty.clone(),
                };
                let tag = self.defs.datatypes().constructor_tag(&c, term)?;
                Some(V::Variant(c, tag, values.into()))
            }
            _ => None,
        }
    }

    fn eval(&mut self, t: &T, env: &mut Env, depth: usize) -> Option<V> {
        if depth > MAX_DEPTH {
            return None;
        }
        self.fuel = self.fuel.checked_sub(1)?;
        let d = depth + 1;
        let v = match t {
            T::Var(id) => env.get(id)?.clone(),
            T::Int(n) => V::Int(i128::try_from(n).ok()?),
            T::Unit => V::Unit,
            T::True | T::False => V::Prop(*t == T::True),
            T::BTrue | T::BFalse => V::Bool(*t == T::BTrue),
            T::NoneLit(c) => V::Opt(c.clone(), None),
            T::SpecFn { module, name } => self.call(module, name, vec![], d)?,
            T::App(head, xs) => self.apply(t, head, xs, env, d)?,
            T::Ctor { .. } => self.apply(t, t, &[], env, d)?,
            T::Infix(op, a, b) => {
                let v = self.eval(a, env, d)?;
                match (&v, op) {
                    (V::Prop(false), Op::Imp) | (V::Prop(true), Op::Or) => V::Prop(true),
                    (V::Prop(false), Op::And) => V::Prop(false),
                    _ => binary(*op, v, self.eval(b, env, d)?)?,
                }
            }
            T::Not(a) => V::Prop(!self.eval(a, env, d)?.prop()?),
            T::BNot(a) => {
                let V::Bool(b) = self.eval(a, env, d)? else {
                    return None;
                };
                V::Bool(!b)
            }
            T::Neg(a) => {
                let V::Int(i) = self.eval(a, env, d)? else {
                    return None;
                };
                V::Int(i.checked_neg()?)
            }
            T::ListLit(c, xs) => {
                if xs.len() > MAX_WIDTH {
                    return None;
                }
                let items = xs
                    .iter()
                    .map(|x| self.eval(x, env, d))
                    .collect::<Option<Vec<_>>>()?;
                if items.iter().any(|v| v.ty() != *c) {
                    return None;
                }
                V::List(c.clone(), items.into())
            }
            T::StructLit(c, fs) => self.record(c, fs, env, d)?,
            T::Proj(s, name) => {
                let V::Record(_, fs) = self.eval(s, env, d)? else {
                    return None;
                };
                fs.iter().find(|(k, _)| k == name)?.1.clone()
            }
            T::Forall(b, c, body) => V::Prop(self.forall(b.id, c, body, env, d)?),
            T::Let(b, c, rhs, body) => {
                let x = self.eval(rhs, env, d)?;
                if *c != x.ty() {
                    return None;
                }
                self.scoped(env, b.id, x, body, d)?
            }
            T::Ite(g, a, b)
            | T::Dite(_, g, a, b)
            | T::CIte(_, g, a, b)
            | T::CDite(_, _, g, a, b) => {
                let branch = if self.eval(g, env, d)?.prop()? { a } else { b };
                let v = self.eval(branch, env, d)?;
                if let T::CIte(c, ..) | T::CDite(c, ..) = t {
                    if v.ty() != *c {
                        return None;
                    }
                }
                v
            }
            T::Match(s, arms) if arms.len() <= MAX_WIDTH => {
                let V::Opt(_, x) = self.eval(s, env, d)? else {
                    return None;
                };
                for (p, body) in arms {
                    match (p, &x) {
                        (Pat::Some(Some(b)), Some(x)) => {
                            return self.scoped(env, b.id, (**x).clone(), body, d)
                        }
                        (Pat::Some(None), Some(_)) | (Pat::None, None) | (Pat::Wild, _) => {
                            return self.eval(body, env, d)
                        }
                        (Pat::Ctor { .. }, _) => return None,
                        _ => {}
                    }
                }
                return None;
            }
            _ => return None,
        };
        let mut room = self.fuel.min(MAX_SIZE);
        let before = room;
        v.charge(&mut room)?;
        self.fuel -= before - room;
        Some(v)
    }
}

/// Evaluate only closed conclusions, independently of any hypotheses. The
/// ordinary checker still demands a certificate for the resulting proposition.
pub(super) fn prepare(goal: &Goal, definitions: &DefinitionBodies) -> R<Goal> {
    if !goal.binders.is_empty() {
        return Err("expected a closed conclusion".into());
    }
    let mut ev = Eval {
        defs: definitions,
        fuel: MAX_VISITS,
        extended: false,
    };
    let result = ev.eval(&goal.claim, &mut Env::new(), 0);
    if ev.fuel == 0 {
        return Err(LIMIT.into());
    }
    let Some(V::Prop(b)) = result else {
        return Err("unsupported closed evaluation".into());
    };
    if !ev.extended {
        return Err("no closed collection or recursive guard".into());
    }
    Ok(Goal {
        binders: vec![],
        hyps: vec![],
        claim: if b { T::True } else { T::False },
    })
}
