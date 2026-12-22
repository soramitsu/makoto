//! Definitional reduction on concrete arguments of verifier-regenerated terms.
//! Only declarations admitted by DefinitionBodies are available. Each invocation
//! starts with a fresh environment and executes the domain guard and default.
mod big_examples;
pub(crate) use big_examples::BigExamples;
pub(crate) mod context;
mod contract_cases;
mod interval;
mod sparse;
use crate::defs::Definition;
use crate::term::{app1, int, nat, Bid, Carrier, Op, Pat, Term};
use crate::{Datatypes, Goal};
use sparse::Sparse;
use std::collections::{BTreeMap, HashMap};
use std::sync::Arc;

#[derive(Clone, Debug)]
pub(crate) struct Body {
    pub(crate) params: Vec<(Bid, Carrier)>,
    pub(crate) result: Carrier,
    pub(crate) term: Term,
}

#[derive(Clone, Default, Debug)]
pub(crate) struct Bodies(BTreeMap<String, BTreeMap<String, Body>>);

impl Bodies {
    pub(crate) fn get(&self, module: &str, name: &str) -> Option<&Body> {
        self.0.get(module)?.get(name)
    }

    pub(crate) fn insert(&mut self, m: &str, f: &str, def: &Definition) {
        self.0.entry(m.into()).or_default().insert(
            f.into(),
            Body {
                params: def
                    .params
                    .iter()
                    .map(|(b, c, _)| (b.id, c.clone()))
                    .collect(),
                result: def.result.clone(),
                term: def.body.clone(),
            },
        );
    }
    pub(crate) fn integer_image(
        &self,
        m: &str,
        n: &str,
        args: Vec<(i128, i128)>,
    ) -> Option<(i128, i128)> {
        interval::evaluate(self, m, n, args)
    }
    pub(crate) fn evaluate_context(&self, goal: &mut Goal, types: &Datatypes) -> bool {
        context::reduce(self, goal, types)
    }
    pub(crate) fn reduce(&self, goal: &mut Goal, types: &Datatypes) {
        let mut ev = Eval {
            defs: self,
            types,
            fuel: 180_000,
            cache: HashMap::new(),
            cache_room: 32_768,
            deferred: false,
            request: None,
            missing: None,
        };
        if goal.binders.is_empty() && goal.hyps.is_empty() {
            ev.fuel = 10_000_000;
            ev.cache_room = 500_000;
            if let Some(V::Prop(result)) = ev.run(&goal.claim, &mut Env::new()) {
                goal.claim = if result { Term::True } else { Term::False };
                return;
            }
            // A partial computation proves nothing. Try the bounded symbolic reductions.
            ev.fuel = 180_000;
        }
        let outer: BTreeMap<_, _> = goal.binders.iter().map(|b| (b.bv.id, &b.carrier)).collect();
        let mut env = Env::new();
        for h in &mut goal.hyps {
            ev.rewrite(&mut h.term, &mut env, 0);
            ev.learn(&h.term, &outer, &mut env);
        }
        ev.rewrite(&mut goal.claim, &mut env, 0);
    }
}

type Env = BTreeMap<Bid, V>;

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
enum V {
    Int(i128),
    Nat(u32),
    Prop(bool),
    Bool(bool),
    Unit,
    List(Carrier, Arc<[V]>),
    // Ordinary lists always fit MAX_SIZE nodes. A longer constant list has
    // exactly one representation, so structural equality is still extensional.
    Repeat(Carrier, u32, Arc<V>),
    Sparse(Sparse),
    Option(Carrier, Option<Arc<V>>),
    Record(Carrier, Arc<[(String, V)]>),
    Enum(Carrier, String),
}

const MAX_SIZE: usize = 4096;

impl V {
    fn carrier(&self) -> Option<Carrier> {
        Some(match self {
            Self::Int(_) => Carrier::Int,
            Self::Bool(_) => Carrier::Bool,
            Self::Prop(_) => Carrier::Prop,
            Self::Unit => Carrier::Unit,
            Self::Nat(_) => return None,
            Self::List(c, _) | Self::Repeat(c, _, _) => Carrier::List(Box::new(c.clone())),
            Self::Sparse(_) => Carrier::List(Box::new(Carrier::Int)),
            Self::Option(c, _) => Carrier::Option(Box::new(c.clone())),
            Self::Record(c, _) | Self::Enum(c, _) => c.clone(),
        })
    }
    fn number(&self) -> Option<i128> {
        if let Self::Int(n) = self {
            Some(*n)
        } else {
            None
        }
    }
    fn truth(&self) -> Option<bool> {
        if let Self::Prop(b) = self {
            Some(*b)
        } else {
            None
        }
    }
    fn size(&self, room: &mut usize) -> Option<()> {
        *room = room.checked_sub(1)?;
        match self {
            // List construction checks the carrier of every element. Scalar
            // elements occupy exactly one node each, including on cache hits.
            Self::List(Carrier::Int | Carrier::Bool | Carrier::Prop | Carrier::Unit, vs) => {
                *room = room.checked_sub(vs.len())?;
                Some(())
            }
            Self::List(_, vs) => vs.iter().try_for_each(|v| v.size(room)),
            Self::Record(_, fs) => fs.iter().try_for_each(|(_, v)| v.size(room)),
            Self::Option(_, Some(v)) | Self::Repeat(_, _, v) => v.size(room),
            Self::Sparse(s) => {
                *room = room.checked_sub(1 + 3 * s.changes())?;
                Some(())
            }
            _ => Some(()),
        }
    }
    fn bounded(self) -> Option<Self> {
        self.size(&mut { MAX_SIZE })?;
        Some(self)
    }

    // A countdown often passes one immutable input to every recursive
    // call. Charge its backing cells once while consecutive keys share
    // that allocation, and one node for every retained argument. This
    // discount never applies to the per-value or per-call size limits.
    fn cache_argument(&self, room: &mut usize, previous: &mut Option<Arc<[V]>>) -> Option<()> {
        if let Self::List(Carrier::Int, xs) = self {
            if previous.as_ref().is_some_and(|last| Arc::ptr_eq(last, xs)) {
                *room = room.checked_sub(1)?;
                return Some(());
            }
            *previous = Some(xs.clone());
        }
        self.size(room)
    }

    fn term(&self) -> Term {
        match self {
            Self::Int(n) => int(*n),
            Self::Nat(n) => nat(*n),
            Self::Bool(true) => Term::BTrue,
            Self::Bool(false) => Term::BFalse,
            Self::Prop(true) => Term::True,
            Self::Prop(false) => Term::False,
            Self::Unit => Term::Unit,
            Self::List(c, vs) => Term::ListLit(c.clone(), vs.iter().map(V::term).collect()),
            Self::Repeat(_, n, v) => {
                crate::term::app(Term::Const("List.replicate"), vec![nat(*n), v.term()])
            }
            Self::Sparse(s) => s.term(),
            Self::Record(c, fs) => Term::StructLit(
                c.clone(),
                fs.iter().map(|(k, v)| (k.clone(), v.term())).collect(),
            ),
            Self::Enum(Carrier::Named { module, name }, variant) => Term::Ctor {
                module: module.clone(),
                ty: name.clone(),
                variant: variant.clone(),
            },
            Self::Enum(..) => unreachable!("named enum carrier"),
            Self::Option(c, None) => Term::NoneLit(c.clone()),
            Self::Option(_, Some(x)) => app1("some", x.term()),
        }
    }
}

type Call<'a> = (&'a str, &'a str, Vec<V>);

struct Eval<'a> {
    defs: &'a Bodies,
    types: &'a Datatypes,
    fuel: usize,
    cache: HashMap<Call<'a>, V>,
    deferred: bool,
    request: Option<(Call<'a>, &'a Body)>,
    cache_room: usize,
    missing: Option<Bid>,
}

impl<'a> Eval<'a> {
    // Demand-driven evaluation. A recursive call suspends its parent; the parent
    // restarts with the completed call cached. Recursion depth in the package
    // therefore consumes bounded heap frames rather than the verifier's stack.
    fn run(&mut self, root: &Term, outer: &mut Env) -> Option<V> {
        self.deferred = true;
        self.missing = None;
        let mut stack: Vec<(Call<'a>, &'a Body)> = Vec::new();
        let mut previous = None;
        let answer = loop {
            let result = if let Some(((_, _, args), body)) = stack.last() {
                let mut env = body
                    .params
                    .iter()
                    .zip(args)
                    .map(|((id, _), v)| (*id, v.clone()))
                    .collect();
                self.eval(&body.term, &mut env, 0)
            } else {
                self.eval(root, outer, 0)
            };
            if let Some(job) = self.request.take() {
                if stack.len() >= 2048 || self.fuel == 0 {
                    break None;
                }
                stack.push(job);
            } else {
                let Some(value) = result else {
                    break None;
                };
                let Some((key, body)) = stack.pop() else {
                    break Some(value);
                };
                if value.carrier().as_ref() != Some(&body.result) {
                    break None;
                }
                let mut room = self.cache_room;
                if value.size(&mut room).is_none()
                    || key
                        .2
                        .iter()
                        .any(|a| a.cache_argument(&mut room, &mut previous).is_none())
                    || room == 0
                {
                    break None;
                }
                self.cache_room = room - 1;
                self.cache.insert(key, value);
            }
        };
        self.deferred = false;
        answer
    }
    fn visit(&mut self, depth: usize) -> Option<()> {
        if depth > 192 {
            return None;
        }
        self.fuel = self.fuel.checked_sub(1)?;
        Some(())
    }
    fn scoped(&mut self, env: &mut Env, id: Bid, v: V, term: &Term, d: usize) -> Option<V> {
        if env.contains_key(&id) {
            return None;
        }
        env.insert(id, v);
        let result = self.eval(term, env, d);
        env.remove(&id);
        result
    }
    fn call(&mut self, module: &str, name: &str, args: Vec<V>, depth: usize) -> Option<V> {
        let (m, defs) = self.defs.0.get_key_value(module)?;
        let (f, body) = defs.get_key_value(name)?;
        if body.params.len() != args.len() {
            return None;
        }
        let mut env = Env::new();
        let mut room = MAX_SIZE;
        for ((id, c), v) in body.params.iter().zip(&args) {
            if v.carrier().as_ref() != Some(c) {
                return None;
            }
            v.size(&mut room)?;
            env.insert(*id, v.clone());
        }
        let key = (m.as_str(), f.as_str(), args);
        if let Some(v) = self.cache.get(&key) {
            return Some(v.clone());
        }
        if self.deferred {
            self.request = Some((key, body));
            return None;
        }
        let v = self.eval(&body.term, &mut env, depth)?;
        if v.carrier().as_ref() != Some(&body.result) {
            return None;
        }
        if v.size(&mut room).is_some() {
            let size = 1 + MAX_SIZE - room;
            if self.cache_room >= size {
                self.cache_room -= size;
                self.cache.insert(key, v.clone());
            }
        }
        Some(v)
    }
    fn eval(&mut self, term: &Term, env: &mut Env, d: usize) -> Option<V> {
        self.visit(d)?;
        let n = d + 1;
        let value = match term {
            Term::Var(i) => match env.get(i) {
                Some(v) => v.clone(),
                None => {
                    self.missing = Some(*i);
                    return None;
                }
            },
            Term::Int(x) => V::Int(i128::try_from(x).ok()?),
            Term::Nat(x) => V::Nat(u32::try_from(x).ok()?),
            Term::True => V::Prop(true),
            Term::False => V::Prop(false),
            Term::BTrue => V::Bool(true),
            Term::BFalse => V::Bool(false),
            Term::Unit => V::Unit,
            Term::ListLit(c, xs) => {
                if xs.len() > MAX_SIZE {
                    return None;
                }
                let xs = xs
                    .iter()
                    .map(|x| self.eval(x, env, n))
                    .collect::<Option<Vec<_>>>()?;
                if !xs.iter().all(|x| x.carrier().as_ref() == Some(c)) {
                    return None;
                }
                V::List(c.clone(), xs.into())
            }
            Term::StructLit(c, fs) => {
                let decl = self.types.fields(c)?;
                if decl.len() != fs.len() {
                    return None;
                }
                let mut vs = Vec::with_capacity(fs.len());
                for (k, ty) in decl {
                    let (_, x) = fs.iter().find(|(name, _)| name == k)?;
                    let v = self.eval(x, env, n)?;
                    if v.carrier().as_ref() != Some(ty) {
                        return None;
                    }
                    vs.push((k.clone(), v));
                }
                V::Record(c.clone(), vs.into())
            }
            Term::Ctor {
                module,
                ty,
                variant,
            } => {
                let c = Carrier::Named {
                    module: module.clone(),
                    name: ty.clone(),
                };
                if !self.types.variants(&c)?.contains(variant) {
                    return None;
                }
                V::Enum(c, variant.clone())
            }
            Term::NoneLit(c) => V::Option(c.clone(), None),
            Term::Proj(s, k) => {
                let V::Record(_, fs) = self.eval(s, env, n)? else {
                    return None;
                };
                fs.iter().find(|(name, _)| name == k)?.1.clone()
            }
            Term::StructUpdate(s, k, x) => {
                let V::Record(c, fs) = self.eval(s, env, n)? else {
                    return None;
                };
                let mut fs = fs.to_vec();
                let (_, old) = fs.iter_mut().find(|(name, _)| name == k)?;
                let new = self.eval(x, env, n)?;
                if old.carrier() != new.carrier() {
                    return None;
                }
                *old = new;
                V::Record(c, fs.into())
            }
            Term::Match(s, arms) => {
                let v = self.eval(s, env, n)?;
                for (p, body) in arms {
                    match (p, &v) {
                        (Pat::Wild, _)
                        | (Pat::None, V::Option(_, None))
                        | (Pat::Some(None), V::Option(_, Some(_))) => {
                            return self.eval(body, env, n)
                        }
                        (Pat::Some(Some(b)), V::Option(_, Some(x))) => {
                            return self.scoped(env, b.id, (**x).clone(), body, n)
                        }
                        (
                            Pat::Ctor {
                                module,
                                ty,
                                variant,
                            },
                            V::Enum(Carrier::Named { module: m, name: t }, k),
                        ) if (module, ty, variant) == (m, t, k) => return self.eval(body, env, n),
                        _ => {}
                    }
                }
                return None;
            }
            Term::Not(x) => V::Prop(!self.eval(x, env, n)?.truth()?),
            Term::Neg(x) => V::Int(self.eval(x, env, n)?.number()?.checked_neg()?),
            Term::BNot(x) => {
                let V::Bool(b) = self.eval(x, env, n)? else {
                    return None;
                };
                V::Bool(!b)
            }
            Term::Let(b, c, r, body) => {
                let v = self.eval(r, env, n)?;
                if v.carrier().as_ref() != Some(c) {
                    return None;
                }
                return self.scoped(env, b.id, v, body, n);
            }
            Term::Ite(c, a, b)
            | Term::Dite(_, c, a, b)
            | Term::CIte(_, c, a, b)
            | Term::CDite(_, _, c, a, b) => {
                // Proof witnesses have no entry in the data environment.
                let test = self.eval(c, env, n)?.truth()?;
                let v = self.eval(if test { a } else { b }, env, n)?;
                if let Term::CIte(ty, ..) | Term::CDite(ty, ..) = term {
                    if v.carrier().as_ref() != Some(ty) {
                        return None;
                    }
                }
                v
            }
            Term::Infix(op, a, b) => {
                let a = self.eval(a, env, n)?;
                match (&a, op) {
                    (V::Prop(false), Op::And) => return Some(V::Prop(false)),
                    (V::Prop(false), Op::Imp) | (V::Prop(true), Op::Or) => {
                        return Some(V::Prop(true))
                    }
                    _ => {}
                }
                binary(*op, &a, &self.eval(b, env, n)?)?
            }
            Term::SpecFn { module, name } => return self.call(module, name, Vec::new(), n),
            Term::App(head, xs) => {
                let vs = xs
                    .iter()
                    .map(|x| self.eval(x, env, n))
                    .collect::<Option<Vec<_>>>()?;
                match head.as_ref() {
                    Term::Const(f) => self.builtin(f, &vs)?,
                    Term::SpecFn { module, name } => return self.call(module, name, vs, n),
                    _ => return None,
                }
            }
            Term::Forall(b, c, body) => {
                if let Some((list, bound, lo, hi)) = crate::footprint::element_guard(term) {
                    // A variable or projection path from a different binder
                    // cannot depend on the quantified index.
                    let mut root = list;
                    while let Term::Proj(base, _) = root {
                        root = base;
                    }
                    if matches!(root, Term::Var(id) if *id != b.id) && !env.contains_key(&b.id) {
                        let covers = |len: usize| bound.is_none() || bound == Some(len as i128);
                        match self.eval(list, env, n) {
                            Some(V::List(Carrier::Int, vs)) if covers(vs.len()) => {
                                self.fuel = self.fuel.checked_sub(vs.len())?;
                                let mut within = true;
                                for v in vs.iter() {
                                    within &= (lo..=hi).contains(&v.number()?);
                                    if !within {
                                        break;
                                    }
                                }
                                return Some(V::Prop(within));
                            }
                            Some(V::Repeat(Carrier::Int, len, item)) if covers(len as usize) => {
                                return Some(V::Prop(
                                    len == 0 || (lo..=hi).contains(&item.number()?),
                                ));
                            }
                            Some(V::Sparse(s)) if covers(s.len() as usize) => {
                                self.fuel = self.fuel.checked_sub(1 + s.changes())?;
                                return Some(V::Prop(s.within(lo, hi)));
                            }
                            _ => {}
                        }
                    }
                }
                return self.quantified(true, b.id, c, body, env, n);
            }
            Term::Exists(b, c, body) => return self.quantified(false, b.id, c, body, env, n),
            _ => return None,
        };
        value.bounded()
    }
    fn quantified(
        &mut self,
        all: bool,
        id: Bid,
        c: &Carrier,
        body: &Term,
        env: &mut Env,
        d: usize,
    ) -> Option<V> {
        let (guard, tail) = match body {
            Term::Infix(Op::Imp, g, p) if all => (g, p),
            Term::Infix(Op::And, g, p) if !all => (g, p),
            Term::Ite(g, p, e)
            | Term::Dite(_, g, p, e)
            | Term::CIte(Carrier::Prop, g, p, e)
            | Term::CDite(Carrier::Prop, _, g, p, e)
                if matches!((all, e.as_ref()), (true, Term::True) | (false, Term::False)) =>
            {
                (g, p)
            }
            _ => return None,
        };
        if env.contains_key(&id) {
            return None;
        }
        // Forall x, opt = some x -> P x. Constructor injection leaves at most one instance.
        if let Term::Infix(Op::Eq, opt, some) = guard.as_ref() {
            if let Term::App(h, args) = some.as_ref() {
                if matches!(h.as_ref(), Term::Const("some")) && args.as_slice() == [Term::Var(id)] {
                    let V::Option(ty, item) = self.eval(opt, env, d)? else {
                        return None;
                    };
                    if &ty != c {
                        return None;
                    }
                    return match item {
                        Some(x) => Some(V::Prop(
                            self.scoped(env, id, (*x).clone(), tail, d)?.truth()?,
                        )),
                        None => Some(V::Prop(all)),
                    };
                }
            }
        }
        if *c != Carrier::Int {
            return None;
        }
        let (lo, hi, p) = match (guard.as_ref(), tail.as_ref()) {
            (Term::Infix(Op::And, a, b), p) => (a.as_ref(), b.as_ref(), p),
            (a, Term::Infix(Op::Imp, b, p)) if all && matches!(body, Term::Infix(Op::Imp, ..)) => {
                (a, b.as_ref(), p.as_ref())
            }
            _ => return None,
        };
        let (Term::Infix(Op::Le, lo, x), Term::Infix(Op::Lt, y, hi)) = (lo, hi) else {
            return None;
        };
        if x.as_ref() != &Term::Var(id) || y.as_ref() != &Term::Var(id) {
            return None;
        }
        let lo = self.eval(lo, env, d)?.number()?;
        let hi = self.eval(hi, env, d)?.number()?;
        if hi > lo && lo.abs_diff(hi) > MAX_SIZE as u128 {
            return None;
        }
        for i in lo..hi {
            if self.scoped(env, id, V::Int(i), p, d)?.truth()? != all {
                return Some(V::Prop(!all));
            }
        }
        Some(V::Prop(all))
    }
    fn default(&self, c: &Carrier, d: usize, room: &mut usize) -> Option<V> {
        *room = room.checked_sub(1)?;
        if d > 64 {
            return None;
        }
        Some(match c {
            Carrier::Int => V::Int(0),
            Carrier::Bool => V::Bool(false),
            Carrier::Unit => V::Unit,
            Carrier::List(x) => V::List((**x).clone(), Arc::new([])),
            Carrier::Vector(x) => V::Record(
                c.clone(),
                vec![
                    ("elems".into(), V::List((**x).clone(), Arc::new([]))),
                    ("cap".into(), V::Int(0)),
                ]
                .into(),
            ),
            Carrier::Option(x) => V::Option((**x).clone(), None),
            Carrier::Named { .. } => {
                if let Some(vs) = self.types.variants(c) {
                    V::Enum(c.clone(), vs.first()?.clone())
                } else {
                    let fields = self
                        .types
                        .fields(c)?
                        .iter()
                        .map(|(k, x)| Some((k.clone(), self.default(x, d + 1, room)?)))
                        .collect::<Option<Vec<_>>>()?;
                    V::Record(c.clone(), fields.into())
                }
            }
            Carrier::Prop | Carrier::Map(..) | Carrier::Set(_) => return None,
        })
    }
    fn builtin(&mut self, f: &str, args: &[V]) -> Option<V> {
        Some(match (f, args) {
            ("decide" | "Makoto.toBool", [V::Prop(b)]) => V::Bool(*b),
            ("Option.isSome", [V::Option(_, v)]) => V::Bool(v.is_some()),
            ("some", [x]) => V::Option(x.carrier()?, Some(Arc::new(x.clone()))),
            ("Makoto.Seq.len", [V::Repeat(_, n, _)]) => V::Int(i128::from(*n)),
            ("Makoto.Seq.len", [V::Sparse(s)]) => V::Int(i128::from(s.len())),
            ("Makoto.Seq.get", [V::Sparse(s), V::Int(i)]) => V::Int(s.get(*i)),
            ("Makoto.Seq.update", [V::Repeat(Carrier::Int, n, v), V::Int(i), V::Int(x)]) => {
                Sparse::new(*n, v.number()?).update(*i, *x)?
            }
            ("Makoto.Seq.update", [V::Sparse(s), V::Int(i), V::Int(x)]) => {
                self.fuel = self.fuel.checked_sub(s.changes())?;
                s.clone().update(*i, *x)?
            }
            ("Makoto.Seq.subrange", [V::Sparse(s), V::Int(a), V::Int(b)]) => {
                self.fuel = self.fuel.checked_sub(s.changes())?;
                s.subrange(*a, *b)
            }
            ("Makoto.Seq.get", [V::Repeat(c, n, v), V::Int(i)]) => {
                if (0..i128::from(*n)).contains(i) {
                    (**v).clone()
                } else {
                    self.default(c, 0, &mut { MAX_SIZE })?
                }
            }
            ("Makoto.Seq.subrange", [V::Repeat(_, n, v), V::Int(a), V::Int(b)]) => {
                let lo = (*a).clamp(0, i128::from(*n));
                let hi = (*b).clamp(lo, i128::from(*n));
                repeat((hi - lo) as u32, v)?
            }
            ("Makoto.Seq.len", [V::List(_, xs)]) => V::Int(xs.len() as i128),
            ("Makoto.Seq.get", [V::List(c, xs), V::Int(i)]) => {
                match usize::try_from(*i).ok().and_then(|at| xs.get(at)) {
                    Some(v) => v.clone(),
                    None => self.default(c, 0, &mut { MAX_SIZE })?,
                }
            }
            ("Makoto.Seq.update", [V::List(c, xs), V::Int(i), v])
                if v.carrier().as_ref() == Some(c) =>
            {
                match usize::try_from(*i).ok().filter(|at| *at < xs.len()) {
                    None => args[0].clone(),
                    Some(at) => {
                        let mut xs = xs.to_vec();
                        xs[at] = v.clone();
                        V::List(c.clone(), xs.into())
                    }
                }
            }
            ("Makoto.Seq.subrange", [V::List(c, xs), V::Int(a), V::Int(b)]) => {
                let lo = (*a).clamp(0, xs.len() as i128) as usize;
                let hi = (*b).clamp(lo as i128, xs.len() as i128) as usize;
                V::List(c.clone(), Arc::from(&xs[lo..hi]))
            }
            ("Makoto.Seq.push", [V::List(c, xs), v])
                if xs.len() + 1 < MAX_SIZE && v.carrier().as_ref() == Some(c) =>
            {
                let mut xs = xs.to_vec();
                xs.push(v.clone());
                V::List(c.clone(), xs.into())
            }
            ("Makoto.Seq.concat", [V::List(c, xs), V::List(t, ys)])
                if c == t && xs.len() + ys.len() < MAX_SIZE =>
            {
                let mut xs = xs.to_vec();
                xs.extend(ys.iter().cloned());
                V::List(c.clone(), xs.into())
            }
            ("List.replicate", [V::Nat(n), v]) => repeat(*n, v)?,
            ("Int.tdiv", [V::Int(a), V::Int(b)]) => {
                V::Int(if *b == 0 { 0 } else { a.checked_div(*b)? })
            }
            ("Int.tmod", [V::Int(a), V::Int(b)]) => {
                V::Int(if *b == 0 { *a } else { a.checked_rem(*b)? })
            }
            ("Makoto.pow2", [V::Int(k)]) => {
                V::Int(2i128.checked_pow(u32::try_from((*k).max(0)).ok()?)?)
            }
            (
                "Makoto.band" | "Makoto.bor" | "Makoto.bxor",
                [V::Nat(w), V::Bool(s), V::Int(a), V::Int(b)],
            ) if *w <= 64 => {
                let modulus = 1i128 << w;
                let bits = match f {
                    "Makoto.band" => a & b,
                    "Makoto.bor" => a | b,
                    _ => a ^ b,
                } & (modulus - 1);
                V::Int(if *s && *w > 0 && bits >= modulus / 2 {
                    bits - modulus
                } else {
                    bits
                })
            }
            _ => return None,
        })
    }
    // Only earlier unconditional equalities supply values of outer SSA variables.
    fn learn(&mut self, t: &Term, outer: &BTreeMap<Bid, &Carrier>, env: &mut Env) {
        if let Term::Infix(Op::And, a, b) = t {
            self.learn(a, outer, env);
            self.learn(b, outer, env);
        }
        if let Term::Infix(Op::Eq, a, b) = t {
            for (x, r) in [(a, b), (b, a)] {
                if let Term::Var(id) = x.as_ref() {
                    if let Some(c) = outer.get(id) {
                        if !env.contains_key(id) {
                            if let Some(v) = self.eval(r, env, 0) {
                                if v.carrier().as_ref() == Some(c) {
                                    env.insert(*id, v);
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    fn rewrite(&mut self, t: &mut Term, env: &mut Env, d: usize) {
        if self.fuel == 0 || d > 192 {
            return;
        }
        if let Some(v) = self.eval(t, env, d) {
            let mut room = self.fuel.min(MAX_SIZE);
            let before = room;
            if v.size(&mut room).is_some() {
                self.fuel -= before - room;
                *t = v.term();
            }
            return;
        }
        let mut child = |x: &mut Term| self.rewrite(x, env, d + 1);
        match t {
            Term::App(_, xs) | Term::ListLit(_, xs) => xs.iter_mut().for_each(child),
            Term::Infix(_, a, b) | Term::StructUpdate(a, _, b) | Term::Let(_, _, a, b) => {
                child(a);
                child(b);
            }
            Term::Not(x)
            | Term::Neg(x)
            | Term::BNot(x)
            | Term::Proj(x, _)
            | Term::Forall(_, _, x)
            | Term::Exists(_, _, x) => child(x),
            Term::Ite(c, a, b)
            | Term::CIte(_, c, a, b)
            | Term::Dite(_, c, a, b)
            | Term::CDite(_, _, c, a, b) => {
                child(c);
                child(a);
                child(b);
            }
            Term::Match(s, arms) => {
                child(s);
                for (_, x) in arms {
                    child(x);
                }
            }
            Term::StructLit(_, fs) => {
                for (_, x) in fs {
                    child(x);
                }
            }
            _ => {}
        }
    }
}

fn repeat(n: u32, value: &V) -> Option<V> {
    let c = value.carrier()?;
    if (n as usize) >= MAX_SIZE {
        return Some(V::Repeat(c, n, Arc::new(value.clone())));
    }
    let mut room = MAX_SIZE;
    value.size(&mut room)?;
    if n as usize * (MAX_SIZE - room) >= MAX_SIZE {
        return None;
    }
    Some(V::List(c, vec![value.clone(); n as usize].into()))
}

fn binary(op: Op, a: &V, b: &V) -> Option<V> {
    if matches!(op, Op::Eq | Op::Ne) && a.carrier() == b.carrier() {
        return Some(V::Prop((a == b) == (op == Op::Eq)));
    }
    if let (V::Prop(a), V::Prop(b)) = (a, b) {
        return Some(V::Prop(match op {
            Op::And => *a && *b,
            Op::Or => *a || *b,
            Op::Imp => !*a || *b,
            Op::Iff => a == b,
            _ => return None,
        }));
    }
    let (a, b) = (a.number()?, b.number()?);
    Some(match op {
        Op::Add => V::Int(a.checked_add(b)?),
        Op::Sub => V::Int(a.checked_sub(b)?),
        Op::Mul => V::Int(a.checked_mul(b)?),
        Op::Div => V::Int(if b == 0 { 0 } else { a.checked_div_euclid(b)? }),
        Op::Mod => V::Int(if b == 0 { a } else { a.checked_rem_euclid(b)? }),
        Op::Lt => V::Prop(a < b),
        Op::Le => V::Prop(a <= b),
        Op::Gt => V::Prop(a > b),
        Op::Ge => V::Prop(a >= b),
        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::term::{and, app, eq, imp, le, lt, Bv};
    use crate::{GoalBinder, Hyp};

    fn reduced(t: Term) -> Term {
        let mut g = Goal {
            binders: vec![],
            hyps: vec![],
            claim: t,
        };
        Bodies::default().reduce(&mut g, &Datatypes::default());
        g.claim
    }
    fn op(f: &'static str, xs: Vec<Term>) -> Term {
        app(Term::Const(f), xs)
    }
    #[test]
    fn sequence_defaults_signed_bits_and_quotients_match_the_prelude() {
        let list = Term::ListLit(Carrier::Int, vec![int(7), int(8), int(9)]);
        for (a, b, ilen) in [(-5, 2, 2), (2, 1, 0), (3, 5, 0), (1, 9, 2)] {
            assert_eq!(
                reduced(app1(
                    "Makoto.Seq.len",
                    op("Makoto.Seq.subrange", vec![list.clone(), int(a), int(b)])
                )),
                int(ilen)
            );
        }
        assert_eq!(
            reduced(op("Makoto.Seq.get", vec![list.clone(), int(-1)])),
            int(0)
        );
        assert_eq!(
            reduced(op("Makoto.Seq.update", vec![list.clone(), int(3), int(20)])),
            list
        );
        assert_eq!(
            reduced(op(
                "Makoto.bxor",
                vec![nat(8), Term::BTrue, int(255), int(0)]
            )),
            int(-1)
        );
        assert_eq!(reduced(op("Int.tdiv", vec![int(-5), int(2)])), int(-2));
        assert_eq!(
            reduced(crate::term::infix(Op::Div, int(-5), int(2))),
            int(-3)
        );
    }
    #[test]
    fn evaluates_the_exact_guard_of_a_call_with_fresh_parameter_scope() {
        let x = Bv::new("x");
        let f = Term::SpecFn {
            module: "m".into(),
            name: "f".into(),
        };
        let recur = app(
            f.clone(),
            vec![crate::term::infix(Op::Sub, x.var(), int(1))],
        );
        let body = Term::Dite(
            Bv::witness(),
            Box::new(le(int(0), x.var())),
            Box::new(Term::Ite(
                Box::new(eq(x.var(), int(0))),
                Box::new(int(5)),
                Box::new(crate::term::infix(Op::Add, int(1), recur)),
            )),
            Box::new(int(101)),
        );
        let mut defs = Bodies::default();
        defs.0.entry("m".into()).or_default().insert(
            "f".into(),
            Body {
                params: vec![(x.id, Carrier::Int)],
                result: Carrier::Int,
                term: body,
            },
        );
        for (v, expected) in [(-1, 101), (0, 5), (3, 8)] {
            let mut g = Goal {
                binders: vec![],
                hyps: vec![],
                claim: app(f.clone(), vec![int(v)]),
            };
            defs.reduce(&mut g, &Datatypes::default());
            assert_eq!(g.claim, int(expected));
        }
    }
    #[test]
    fn only_unconditional_facts_bind_outer_variables() {
        let b = Bv::new("v");
        let y = Bv::new("v");
        let mut g = Goal {
            binders: vec![GoalBinder {
                bv: b.clone(),
                source: String::new(),
                carrier: Carrier::Int,
            }],
            hyps: vec![Hyp {
                origin: String::new(),
                term: imp(Term::False, eq(b.var(), int(11))),
            }],
            claim: eq(b.var(), int(11)),
        };
        Bodies::default().reduce(&mut g, &Datatypes::default());
        assert_ne!(g.claim, Term::True);
        g.hyps.push(Hyp {
            origin: String::new(),
            term: eq(b.var(), int(9)),
        });
        Bodies::default().reduce(&mut g, &Datatypes::default());
        assert_eq!(g.claim, Term::False);
        let guarded = |lo, hi| {
            Term::Forall(
                y.clone(),
                Carrier::Int,
                Box::new(imp(
                    and(le(int(lo), y.var()), lt(y.var(), int(hi))),
                    eq(y.var(), int(4)),
                )),
            )
        };
        assert_eq!(reduced(guarded(4, 5)), Term::True);
        assert_eq!(reduced(guarded(4, 6)), Term::False);
    }
}

#[cfg(test)]
mod observations;
