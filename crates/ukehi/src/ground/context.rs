//! Fixed-point propagation of concrete facts through strictly positive
//! hypotheses. It is enough to determine the values observed by the claim.
//! Mutable output contents can be recovered from a known length and facts
//! fixing each in-range element; a missing cell leaves the list symbolic.
use super::*;
use crate::term::Bv;
use std::collections::BTreeSet;

mod observations;
mod options;
mod projected_lists;
mod updates;

#[derive(Clone)]
struct Known<'a> {
    branch_budget: usize,
    value_budget: usize,
    schemas: Option<&'a crate::DefinitionBodies>,
    payloads: BTreeMap<Bid, Bid>,
    codecs: HashMap<(String, String, usize), Option<i128>>,
    outer: BTreeMap<Bid, &'a Carrier>,
    env: Env,
    aliases: BTreeMap<Bid, Bid>,
    fields: BTreeMap<(Bid, Vec<String>), V>,
    projected_lists: BTreeMap<(Bid, Vec<String>), Bid>,
    integer_calls: HashMap<Term, i128>,
    lengths: BTreeMap<Bid, usize>,
    cells: BTreeMap<(Bid, usize), V>,
    equal_lists: BTreeSet<(Bid, Bid)>,
    universals: Vec<Term>,
    unfold_budget: usize,
    bounds: BTreeMap<(Bid, usize), (Option<i128>, Option<i128>)>,
    changed: bool,
    conflict: bool,
}
impl Known<'_> {
    fn root(&self, id: Bid) -> Bid {
        self.aliases.get(&id).copied().unwrap_or(id)
    }
    // A positive equality may fix one observation of a still-symbolic array
    // or record. Evaluate that observation without fabricating the other cells.
    fn read(&mut self, t: &Term, ev: &mut Eval, d: usize) -> Option<V> {
        if d > 96 || ev.fuel == 0 {
            return None;
        }
        if matches!(t, Term::Forall(..))
            && self
                .universals
                .iter()
                .any(|p| crate::equations::same_formula(p, t))
        {
            return Some(V::Prop(true));
        }
        if let Some(v) = ev.run(t, &mut self.env) {
            return Some(v);
        }
        if let Some(v) = self.integer_calls.get(t) {
            return Some(V::Int(*v));
        }
        ev.fuel = ev.fuel.checked_sub(1)?;
        match t {
            Term::App(f, args) => {
                if let Some(view) = self.projected_observation(f, args) {
                    return self.read(&view, ev, d + 1);
                }
                if self.schemas.is_some()
                    && matches!(f.as_ref(), Term::Const("Makoto.Seq.len" | "Makoto.Seq.get"))
                {
                    if let Some(v) = self.sequence_observation(f, args, ev, d) {
                        return Some(v);
                    }
                }
                match (f.as_ref(), args.as_slice()) {
                    (Term::Const("Option.isSome"), [Term::Var(i)])
                        if self.payloads.contains_key(&self.root(*i)) =>
                    {
                        return Some(V::Bool(true))
                    }
                    (Term::Const("Makoto.Seq.len"), [Term::Var(i)]) => {
                        return self.lengths.get(&self.root(*i)).map(|n| V::Int(*n as i128));
                    }
                    (Term::Const("Makoto.Seq.get"), [Term::Var(id), i]) => {
                        let idx = usize::try_from(self.read(i, ev, d + 1)?.number()?).ok()?;
                        return self.cells.get(&(self.root(*id), idx)).cloned();
                    }
                    (Term::Const("Makoto.Seq.subrange"), [Term::Var(id), a, b])
                        if self.schemas.is_some() =>
                    {
                        // Elements outside the requested slice need not be known.
                        let id = self.root(*id);
                        let Carrier::List(ty) = *self.outer.get(&id)? else {
                            return None;
                        };
                        let n = *self.lengths.get(&id)? as i128;
                        let lo = self.read(a, ev, d + 1)?.number()?.clamp(0, n);
                        let hi = self.read(b, ev, d + 1)?.number()?.clamp(lo, n);
                        if hi - lo > 512 {
                            return None;
                        }
                        let values = (lo..hi)
                            .map(|i| {
                                self.cells
                                    .get(&(id, i as usize))
                                    .filter(|v| v.carrier().as_ref() == Some(ty.as_ref()))
                                    .cloned()
                            })
                            .collect::<Option<Vec<_>>>()?;
                        return V::List((**ty).clone(), values.into()).bounded();
                    }
                    _ => {}
                }
                // A bound parameter can occur inside a compound argument.
                let vals = args
                    .iter()
                    .map(|x| self.read(x, ev, d + 1))
                    .collect::<Option<Vec<_>>>();
                let Some(vals) = vals else {
                    // The declaration can depend on just one known cell or on
                    // the list length. Keep an incomplete list as a variable.
                    let Term::SpecFn { module, name } = f.as_ref() else {
                        return None;
                    };
                    let result = ev.defs.get(module, name)?.result.clone();
                    let body = self.expanded_call(f, args, &result, ev)?;
                    return self.read(&body, ev, d + 1);
                };
                match f.as_ref() {
                    // A failed ordinary evaluation may have reached the
                    // aggregate limit, even when all operands were known.
                    Term::Const(name) => ev.builtin(name, &vals)?.bounded(),
                    Term::SpecFn { .. } => {
                        let closed =
                            crate::term::app((**f).clone(), vals.iter().map(V::term).collect());
                        ev.run(&closed, &mut Env::new())
                    }
                    _ => None,
                }
            }
            Term::Proj(_, _) => {
                let (id, path) = self.projection(t)?;
                self.fields.get(&(id, path)).cloned()
            }
            Term::Infix(op, a, b) => {
                if matches!(op, Op::Eq | Op::Ne) && self.same_list(a, b) {
                    return Some(V::Prop(*op == Op::Eq));
                }
                let lhs = self.read(a, ev, d + 1);
                let rhs = match (&lhs, op) {
                    (Some(V::Prop(false)), Op::And) => return Some(V::Prop(false)),
                    (Some(V::Prop(false)), Op::Imp) | (Some(V::Prop(true)), Op::Or) => {
                        return Some(V::Prop(true))
                    }
                    _ => self.read(b, ev, d + 1),
                };
                if let (Some(a), Some(b)) = (&lhs, &rhs) {
                    return binary(*op, a, b);
                }
                if let Some(V::Prop(b)) = rhs {
                    if (*op == Op::And && !b) || ((*op == Op::Imp || *op == Op::Or) && b) {
                        return Some(V::Prop(b));
                    }
                }
                let bounds = |term: &Term, v: &Option<V>, this: &mut Self, ev: &mut Eval| {
                    if let Some(n) = v.as_ref().and_then(V::number) {
                        return Some((Some(n), Some(n)));
                    }
                    let i = this.slot(term, ev)?;
                    this.bounds.get(&i).copied()
                };
                let ((l, h), (u, v)) = (bounds(a, &lhs, self, ev)?, bounds(b, &rhs, self, ev)?);
                let le = |a: Option<i128>, b| a.zip(b).is_some_and(|(a, b)| a <= b);
                let lt = |a: Option<i128>, b| a.zip(b).is_some_and(|(a, b)| a < b);
                let (yes, no) = match op {
                    Op::Le => (le(h, u), lt(v, l)),
                    Op::Lt => (lt(h, u), le(v, l)),
                    Op::Gt => (lt(v, l), le(h, u)),
                    Op::Ge => (le(v, l), lt(h, u)),
                    _ => return None,
                };
                if yes {
                    Some(V::Prop(true))
                } else if no {
                    Some(V::Prop(false))
                } else {
                    None
                }
            }
            Term::Let(b, c, value, body)
                if !self.env.contains_key(&b.id) && !self.outer.contains_key(&b.id) =>
            {
                let v = self.read(value, ev, d + 1)?;
                if v.carrier().as_ref() != Some(c) {
                    return None;
                }
                self.env.insert(b.id, v);
                let out = self.read(body, ev, d + 1);
                self.env.remove(&b.id);
                out
            }
            Term::Forall(b, Carrier::Int, body) | Term::Exists(b, Carrier::Int, body) => {
                let all = matches!(t, Term::Forall(..));
                let (lower, upper, p) = if all {
                    range_body(b, body)?
                } else {
                    let Term::Infix(Op::And, guard, p) = body.as_ref() else {
                        return None;
                    };
                    let Term::Infix(Op::And, lo, hi) = guard.as_ref() else {
                        return None;
                    };
                    bounded_range(b, lo, hi, p)?
                };
                if self.env.contains_key(&b.id) || self.outer.contains_key(&b.id) {
                    return None;
                }
                let l = self.read(lower, ev, d + 1)?.number()?;
                let h = self.read(upper, ev, d + 1)?.number()?;
                if h > l && l.abs_diff(h) > 256 {
                    return None;
                }
                let mut complete = true;
                for i in l..h {
                    self.env.insert(b.id, V::Int(i));
                    let value = self.read(p, ev, d + 1);
                    self.env.remove(&b.id);
                    match value.and_then(|v| v.truth()) {
                        Some(value) if value != all => return Some(V::Prop(!all)),
                        Some(_) => {}
                        None => complete = false,
                    }
                }
                complete.then_some(V::Prop(all))
            }
            Term::Ite(c, a, b)
            | Term::CIte(_, c, a, b)
            | Term::Dite(_, c, a, b)
            | Term::CDite(_, _, c, a, b) => {
                let yes = self.read(c, ev, d + 1)?.truth()?;
                self.read(if yes { a } else { b }, ev, d + 1)
            }
            Term::Not(p) => Some(V::Prop(!self.read(p, ev, d + 1)?.truth()?)),
            _ => None,
        }
    }
    fn projection(&self, t: &Term) -> Option<(Bid, Vec<String>)> {
        let mut at = t;
        let mut path = Vec::new();
        while let Term::Proj(inner, key) = at {
            path.push(key.clone());
            at = inner;
            if path.len() > 16 || (self.schemas.is_none() && path.len() > 1) {
                return None;
            }
        }
        let Term::Var(id) = at else {
            return None;
        };
        path.reverse();
        Some((self.root(*id), path))
    }
    fn set_field(&mut self, term: &Term, mut value: V, types: &Datatypes) {
        let Some((id, mut path)) = self.projection(term) else {
            return;
        };
        let Some(&mut_ty) = self.outer.get(&id) else {
            return;
        };
        let mut ty = mut_ty;
        let mut parents = Vec::new();
        for key in &path {
            let Some(fs) = types.fields(ty) else {
                return;
            };
            let Some((_, child)) = fs.iter().find(|(k, _)| k == key) else {
                return;
            };
            parents.push((ty, fs));
            ty = child;
        }
        if value.carrier().as_ref() != Some(ty) {
            return;
        }
        while let Some((parent, fs)) = parents.pop() {
            let key = (id, path.clone());
            if let Some(previous) = self.fields.get(&key) {
                self.conflict |= *previous != value;
            } else {
                self.fields.insert(key, value);
                self.changed = true;
            }
            path.pop();
            let Some(fields) = fs
                .iter()
                .map(|(k, _)| {
                    path.push(k.clone());
                    let v = self.fields.get(&(id, path.clone())).cloned();
                    path.pop();
                    Some((k.clone(), v?))
                })
                .collect::<Option<Vec<_>>>()
            else {
                return;
            };
            let Some(record) = V::Record(parent.clone(), fields.into()).bounded() else {
                return;
            };
            value = record;
        }
        self.assign(id, value);
    }

    fn assign(&mut self, k: Bid, v: V) {
        if self.outer.get(&k).copied() != v.carrier().as_ref()
            || v.size(&mut { MAX_SIZE }).is_none()
        {
            return;
        }
        let id = self.root(k);
        if let Some(old) = self.env.get(&id) {
            self.conflict |= old != &v;
        } else {
            self.changed = true;
            self.env.insert(id, v.clone());
            for (&other, &root) in &self.aliases {
                if root == id {
                    self.env.insert(other, v.clone());
                }
            }
        }
    }

    fn expanded_call(
        &mut self,
        f: &Term,
        args: &[Term],
        carrier: &Carrier,
        ev: &mut Eval,
    ) -> Option<Term> {
        let Term::SpecFn { module, name } = f else {
            return None;
        };
        let body = ev.defs.get(module, name)?;
        if body.result != *carrier || self.unfold_budget == 0 {
            return None;
        }
        self.unfold_budget -= 1;
        let mut vals = Vec::new();
        for a in args {
            if matches!(a,Term::Var(id) if self.outer.contains_key(id) && matches!(self.outer[id],Carrier::List(_)))
            {
                vals.push(a.clone());
            } else if let Some(v) = self.read(a, ev, 0) {
                let mut room = 96;
                vals.push(if v.size(&mut room).is_some() {
                    v.term()
                } else {
                    a.clone()
                });
            } else {
                vals.push(a.clone());
            }
        }
        let ids = self.outer.keys().copied().collect();
        crate::equations::applied_body(body, vals, &ids)
    }

    fn slot(&mut self, t: &Term, ev: &mut Eval) -> Option<(Bid, usize)> {
        let Term::App(f, args) = t else {
            return None;
        };
        let (Term::Const("Makoto.Seq.get"), [Term::Var(id), idx]) = (f.as_ref(), args.as_slice())
        else {
            return None;
        };
        if !self.outer.contains_key(id) {
            return None;
        }
        let i = usize::try_from(self.read(idx, ev, 0)?.number()?).ok()?;
        (i < 512).then(|| (self.root(*id), i))
    }
    // If total = digit + radix * rest, a proved digit range [0,radix)
    // determines both subexpressions by uniqueness of Euclidean division.
    fn unroll_sum(&mut self, a: &Term, b: &Term, total: i128, ev: &mut Eval, depth: usize) {
        if let Some(n) = self.read(a, ev, 0).and_then(|x| x.number()) {
            if let Some(m) = total.checked_sub(n) {
                self.value_at(b, V::Int(m), ev, depth + 1);
            }
            return;
        }
        let Term::Infix(Op::Mul, k, rest) = b else {
            return;
        };
        let (k, rest) = if matches!(k.as_ref(), Term::Int(_)) {
            (k, rest)
        } else {
            (rest, k)
        };
        let Term::Int(k) = k.as_ref() else {
            return;
        };
        let Ok(radix) = i128::try_from(k) else {
            return;
        };
        let Some(slot) = self.slot(a, ev) else {
            return;
        };
        if let Some(&(Some(lo), Some(hi))) = self.bounds.get(&slot) {
            if radix > 0 && lo >= 0 && hi < radix {
                self.value_at(a, V::Int(total.rem_euclid(radix)), ev, depth + 1);
                self.value_at(rest, V::Int(total.div_euclid(radix)), ev, depth + 1);
            }
        }
    }
    fn value(&mut self, t: &Term, v: V, ev: &mut Eval) {
        self.value_at(t, v, ev, 0);
    }
    fn value_at(&mut self, t: &Term, v: V, ev: &mut Eval, depth: usize) {
        if depth >= 72 || ev.fuel == 0 {
            return;
        }
        ev.fuel -= 1;
        // A true predicate, including one obtained by negating an impossible
        // branch, contributes all its ordinary positive consequences.
        if self.schemas.is_some()
            && v == V::Prop(true)
            && matches!(t, Term::App(f, _) if matches!(f.as_ref(), Term::SpecFn{..}))
        {
            self.fact(t, ev, depth + 1);
            return;
        }
        if self.schemas.is_some()
            && v == V::Prop(true)
            && matches!(
                t,
                Term::Forall(..) | Term::Infix(Op::And | Op::Or | Op::Imp | Op::Iff, ..)
            )
        {
            self.fact(t, ev, depth + 1);
            return;
        }
        if self.schemas.is_some()
            && matches!(
                t,
                Term::Int(_)
                    | Term::Nat(_)
                    | Term::True
                    | Term::False
                    | Term::BTrue
                    | Term::BFalse
                    | Term::NoneLit(_)
            )
        {
            self.conflict |= ev.run(t, &mut self.env).is_some_and(|actual| actual != v);
            return;
        }
        if let Term::App(f, args) = t {
            if let Some(view) = self.projected_observation(f, args) {
                self.value_at(&view, v, ev, depth + 1);
                return;
            }
        }
        match t {
            Term::App(f, args) if matches!(f.as_ref(), Term::SpecFn { .. }) => {
                if let V::Int(n) = &v {
                    self.observe_integer_call(t, *n, ev, depth);
                }
                if let Some(body) = v
                    .carrier()
                    .and_then(|c| self.expanded_call(f, args, &c, ev))
                {
                    self.value_at(&body, v, ev, depth + 1);
                }
            }
            Term::Ite(p, a, b)
            | Term::CIte(_, p, a, b)
            | Term::Dite(_, p, a, b)
            | Term::CDite(_, _, p, a, b) => {
                if let Some(V::Prop(yes)) = self.read(p, ev, 0) {
                    self.value_at(if yes { a } else { b }, v, ev, depth + 1);
                } else if self.schemas.is_some()
                    && self
                        .read(a, ev, depth + 1)
                        .is_some_and(|actual| actual != v)
                {
                    self.value_at(p, V::Prop(false), ev, depth + 1);
                    self.value_at(b, v, ev, depth + 1);
                } else if self.schemas.is_some()
                    && self
                        .read(b, ev, depth + 1)
                        .is_some_and(|actual| actual != v)
                {
                    self.value_at(p, V::Prop(true), ev, depth + 1);
                    self.value_at(a, v, ev, depth + 1);
                } else if self.schemas.is_some() && self.value_budget > 0 && matches!(v, V::Int(_))
                {
                    self.value_budget -= 1;
                    // Each test starts with a private copy of the context. No
                    // speculative assignment may reach the other branch.
                    for (flag, arm, other) in [(true, a, b), (false, b, a)] {
                        let mut probe = self.clone();
                        probe.branch_budget = 0;
                        probe.value_budget = 0;
                        probe.value_at(arm, v.clone(), ev, depth + 1);
                        if probe.conflict
                            || probe.read(p, ev, depth + 1) == Some(V::Prop(!flag))
                            || probe
                                .read(arm, ev, depth + 1)
                                .is_some_and(|actual| actual != v)
                        {
                            self.value_at(p, V::Prop(!flag), ev, depth + 1);
                            self.value_at(other, v, ev, depth + 1);
                            break;
                        }
                    }
                }
            }
            Term::Infix(Op::Sub, a, b) if self.schemas.is_some() => {
                if let V::Int(total) = v {
                    if let Some(n) = self.read(a, ev, 0).and_then(|x| x.number()) {
                        if let Some(n) = n.checked_sub(total) {
                            self.value_at(b, V::Int(n), ev, depth + 1);
                        }
                    } else if let Some(n) = self.read(b, ev, 0).and_then(|x| x.number()) {
                        if let Some(n) = total.checked_add(n) {
                            self.value_at(a, V::Int(n), ev, depth + 1);
                        }
                    }
                }
            }
            Term::Not(p) => {
                if let V::Prop(truth) = v {
                    self.value_at(p, V::Prop(!truth), ev, depth + 1);
                }
            }
            Term::App(f, args) if f.as_ref() == &Term::Const("decide") && args.len() == 1 => {
                if let V::Bool(truth) = v {
                    self.value_at(&args[0], V::Prop(truth), ev, depth + 1);
                }
            }
            Term::Infix(Op::And, a, b) if v == V::Prop(true) => {
                self.value_at(a, v.clone(), ev, depth + 1);
                self.value_at(b, v, ev, depth + 1);
            }
            Term::Infix(Op::Or, a, b) if v == V::Prop(false) => {
                self.value_at(a, v.clone(), ev, depth + 1);
                self.value_at(b, v, ev, depth + 1);
            }
            Term::Infix(Op::Imp, a, b) if self.schemas.is_some() && v == V::Prop(false) => {
                self.fact(a, ev, depth + 1);
                self.value_at(b, v, ev, depth + 1);
            }
            Term::Infix(Op::Add, a, b) => {
                if let V::Int(total) = v {
                    self.unroll_sum(a, b, total, ev, depth);
                    self.unroll_sum(b, a, total, ev, depth);
                }
            }
            Term::Infix(Op::Mul, a, b) => {
                if let V::Int(total) = v {
                    for (known, unknown) in [(a, b), (b, a)] {
                        if let Some(n) = self
                            .read(known, ev, 0)
                            .and_then(|v| v.number())
                            .filter(|n| *n != 0)
                        {
                            if total.checked_rem(n) == Some(0) {
                                if let Some(q) = total.checked_div(n) {
                                    self.value_at(unknown, V::Int(q), ev, depth + 1);
                                }
                            }
                            break;
                        }
                    }
                }
            }
            Term::Var(k) => self.assign(*k, v),
            Term::Infix(Op::Eq, a, b) => {
                for (known, other) in [(a, b), (b, a)] {
                    if let Some(x) = self.read(known, ev, 0) {
                        match (&v, x) {
                            (V::Prop(true), x) => self.value_at(other, x, ev, depth + 1),
                            (V::Prop(false), V::Bool(x)) => {
                                self.value_at(other, V::Bool(!x), ev, depth + 1)
                            }
                            (V::Prop(false), V::Prop(x)) => {
                                self.value_at(other, V::Prop(!x), ev, depth + 1)
                            }
                            _ => {}
                        }
                        break;
                    }
                }
            }
            Term::Proj(_, _) => self.set_field(t, v, ev.types),
            Term::StructLit(c, fs) => {
                if let V::Record(ty, values) = v {
                    if *c == ty {
                        for (key, x) in fs {
                            if let Some((_, v)) = values.iter().find(|(k, _)| k == key) {
                                self.value(x, v.clone(), ev);
                            }
                        }
                    }
                }
            }
            Term::App(f, args) => match (f.as_ref(), args.as_slice(), v) {
                (Term::Const("some"), [x], V::Option(_, Some(v))) => {
                    self.value(x, (*v).clone(), ev)
                }
                (Term::Const("Option.isSome"), [Term::Var(id)], V::Bool(true))
                    if self.schemas.is_some() =>
                {
                    self.some_payload(*id);
                }
                (Term::Const("Option.isSome"), [Term::Var(id)], V::Bool(false)) => {
                    self.conflict |= self.payloads.contains_key(&self.root(*id));
                    if let Some(Carrier::Option(c)) = self.outer.get(id) {
                        self.assign(*id, V::Option((**c).clone(), None));
                    }
                }
                (Term::Const("Makoto.Seq.subrange"), [Term::Var(id), a, b], V::List(_, cells))
                    if self.schemas.is_some() =>
                {
                    let (Some(length), Some(V::Int(a)), Some(V::Int(b))) = (
                        self.lengths.get(&self.root(*id)).copied(),
                        self.read(a, ev, depth + 1),
                        self.read(b, ev, depth + 1),
                    ) else {
                        return;
                    };
                    let lo = a.clamp(0, length as i128);
                    let hi = b.clamp(lo, length as i128);
                    if (hi - lo) as usize != cells.len() {
                        self.conflict = true;
                        return;
                    }
                    for (i, v) in (lo..hi).zip(cells.iter()) {
                        self.value_at(
                            &crate::term::seq_get(Term::Var(*id), int(i)),
                            v.clone(),
                            ev,
                            depth + 1,
                        );
                    }
                }
                (Term::Const("Makoto.Seq.len"), [Term::Var(id)], V::Int(n))
                    if self.outer.contains_key(id)
                        && (0..=if self.schemas.is_some() {
                            67_108_864
                        } else {
                            512
                        })
                            .contains(&n) =>
                {
                    let id = &self.root(*id);
                    self.changed |= !self.lengths.contains_key(id);
                    if self
                        .lengths
                        .insert(*id, n as usize)
                        .is_some_and(|old| old != n as usize)
                    {
                        self.conflict = true;
                    }
                    self.assemble(*id);
                }
                (Term::Const("Makoto.Seq.get"), [Term::Var(id), idx], v)
                    if self.outer.contains_key(id) =>
                {
                    let id = &self.root(*id);
                    if let Some(V::Int(i)) = self.read(idx, ev, 0) {
                        if (0..512).contains(&i) {
                            if self.schemas.is_some() {
                                if let (V::Int(n), Some((lo, hi))) =
                                    (&v, self.bounds.get(&(*id, i as usize)))
                                {
                                    self.conflict |= lo.is_some_and(|bound| *n < bound)
                                        || hi.is_some_and(|bound| *n > bound);
                                }
                            }
                            self.changed |= !self.cells.contains_key(&(*id, i as usize));
                            if self
                                .cells
                                .insert((*id, i as usize), v.clone())
                                .is_some_and(|old| old != v)
                            {
                                self.conflict = true;
                            }
                            self.assemble(*id);
                        }
                    }
                }
                _ => {}
            },
            _ => {}
        }
    }
    fn assemble(&mut self, id: Bid) {
        let (Some(&n), Some(Carrier::List(c))) = (self.lengths.get(&id), self.outer.get(&id))
        else {
            return;
        };
        if n > 512 || self.env.contains_key(&id) {
            return;
        }
        let values = (0..n)
            .map(|i| {
                self.cells
                    .get(&(id, i))
                    .filter(|v| v.carrier().as_ref() == Some(c))
                    .cloned()
            })
            .collect::<Option<Vec<_>>>();
        if let Some(values) = values {
            self.assign(id, V::List((**c).clone(), values.into()));
        }
    }
    fn fact(&mut self, t: &Term, ev: &mut Eval, d: usize) {
        if d > 96 || ev.fuel == 0 || self.conflict {
            return;
        }
        match t {
            Term::Infix(Op::And, a, b) => {
                self.fact(a, ev, d + 1);
                self.fact(b, ev, d + 1);
            }
            Term::Infix(Op::Or, p, q) => {
                if self.read(p, ev, 0) == Some(V::Prop(false)) {
                    self.fact(q, ev, d + 1);
                } else if self.read(q, ev, 0) == Some(V::Prop(false)) {
                    self.fact(p, ev, d + 1);
                }
            }
            Term::Infix(Op::Imp, p, q) => {
                // Predicate declarations encode a rejecting conditional arm
                // as guard → False. Its truth rules out the entire guard.
                if self.schemas.is_some() && q.as_ref() == &Term::False {
                    self.value_at(p, V::Prop(false), ev, d + 1);
                } else if self.read(p, ev, 0) == Some(V::Prop(true)) {
                    self.fact(q, ev, d + 1);
                }
            }
            Term::Let(b, c, value, body)
                if !self.env.contains_key(&b.id) && !self.outer.contains_key(&b.id) =>
            {
                if let Some(v) = self
                    .read(value, ev, 0)
                    .filter(|v| v.carrier().as_ref() == Some(c))
                {
                    self.env.insert(b.id, v);
                    self.fact(body, ev, d + 1);
                    self.env.remove(&b.id);
                }
            }
            Term::Ite(p, a, b)
            | Term::CIte(Carrier::Prop, p, a, b)
            | Term::Dite(_, p, a, b)
            | Term::CDite(Carrier::Prop, _, p, a, b) => {
                // Makoto short-circuit conjunction is printed as a dependent
                // conditional. A true result forces both the test and its
                // selected body when the alternative is literally False.
                if b.as_ref() == &Term::False {
                    self.fact(p, ev, d + 1);
                    self.fact(a, ev, d + 1);
                } else if a.as_ref() == &Term::False {
                    self.value_at(p, V::Prop(false), ev, d + 1);
                    self.fact(b, ev, d + 1);
                } else if let Some(V::Prop(test)) = self.read(p, ev, 0) {
                    self.fact(if test { a } else { b }, ev, d + 1);
                }
            }
            Term::Infix(Op::Eq | Op::Iff, a, b) => {
                if self.schemas.is_some() {
                    if matches!(t, Term::Infix(Op::Eq, ..)) {
                        self.list_equality(a, b);
                    }
                    self.transfer_projected_lists(a, b, ev, d);
                    for (subject, value) in [(a, b), (b, a)] {
                        self.update_fact(subject, value, ev, d);
                        if let (Term::Var(id), Term::App(f, xs)) =
                            (subject.as_ref(), value.as_ref())
                        {
                            if let (Term::Const("some"), [Term::Var(x)]) =
                                (f.as_ref(), xs.as_slice())
                            {
                                self.bind_some(*id, *x);
                            }
                        }
                    }
                }

                // Filling one side can make the other side computable on a later pass.
                if let Some(v) = self.read(a, ev, 0) {
                    self.value(b, v.clone(), ev);
                    if self.read(b, ev, 0).is_some_and(|w| w != v) {
                        self.conflict = true;
                    }
                } else if let Some(v) = self.read(b, ev, 0) {
                    self.value(a, v, ev);
                }
            }
            Term::Match(s, arms) => {
                if self.schemas.is_some() && self.option_contract(s, arms, ev, d) {
                    return;
                }
                let Some(subject) = self.read(s, ev, 0) else {
                    return;
                };
                for (p, body) in arms {
                    match (p, &subject) {
                        (Pat::Wild, _)
                        | (Pat::None, V::Option(_, None))
                        | (Pat::Some(None), V::Option(_, Some(_))) => self.fact(body, ev, d + 1),
                        (Pat::Some(Some(b)), V::Option(_, Some(x))) => {
                            // This arm applies even when its name is in use here, so
                            // no later arm may be assumed.
                            if self.env.contains_key(&b.id) || self.outer.contains_key(&b.id) {
                                return;
                            }
                            self.env.insert(b.id, (**x).clone());
                            self.fact(body, ev, d + 1);
                            self.env.remove(&b.id);
                        }
                        (
                            Pat::Ctor {
                                module,
                                ty,
                                variant,
                            },
                            V::Enum(Carrier::Named { module: m, name: n }, k),
                        ) if (module, ty, variant) == (m, n, k) => self.fact(body, ev, d + 1),
                        _ => continue,
                    }
                    break;
                }
            }
            Term::Not(p) if self.schemas.is_some() => {
                self.conflict |= self.read(p, ev, 0) == Some(V::Prop(true));
                self.value_at(p, V::Prop(false), ev, d + 1);
            }
            Term::False if self.schemas.is_some() => self.conflict = true,
            Term::App(f, args) if d < 72 => {
                if self.schemas.is_some() {
                    if ev.run(t, &mut self.env) == Some(V::Prop(false)) {
                        self.conflict = true;
                        return;
                    }
                    self.codec_fact(f, args, ev, d);
                }

                if let Some(body) = self.expanded_call(f, args, &Carrier::Prop, ev) {
                    self.fact(&body, ev, d + 1);
                }
            }
            Term::Infix(op @ (Op::Le | Op::Lt | Op::Ge | Op::Gt), a, b) => {
                if self.schemas.is_some() && self.read(t, ev, d + 1) == Some(V::Prop(false)) {
                    self.conflict = true;
                    return;
                }
                let (a, b) = if matches!(op, Op::Ge | Op::Gt) {
                    (b, a)
                } else {
                    (a, b)
                };
                let delta = i128::from(matches!(op, Op::Lt | Op::Gt));
                if let Some(idx) = self.slot(a, ev) {
                    if let Some(v) = self
                        .read(b, ev, 0)
                        .and_then(|v| v.number()?.checked_sub(delta))
                    {
                        let hi = &mut self.bounds.entry(idx).or_default().1;
                        let next = Some(hi.map_or(v, |n| n.min(v)));
                        self.changed |= *hi != next;
                        *hi = next;
                    }
                }
                if let Some(idx) = self.slot(b, ev) {
                    if let Some(v) = self
                        .read(a, ev, 0)
                        .and_then(|v| v.number()?.checked_add(delta))
                    {
                        let lo = &mut self.bounds.entry(idx).or_default().0;
                        let next = Some(lo.map_or(v, |n| n.max(v)));
                        self.changed |= *lo != next;
                        *lo = next;
                    }
                }
            }
            Term::Forall(b, Carrier::Int, p) => self.finite(b, p, ev, d),
            _ => {}
        }
    }
    fn finite(&mut self, b: &Bv, p: &Term, ev: &mut Eval, d: usize) {
        let Some((l, h, body)) = range_body(b, p) else {
            return;
        };
        if self.env.contains_key(&b.id) || self.outer.contains_key(&b.id) {
            return;
        }
        if !matches!(body, Term::Infix(Op::Eq | Op::Imp | Op::And, _, _)) {
            return;
        }
        let (Some(V::Int(lo)), Some(V::Int(hi))) = (self.read(l, ev, 0), self.read(h, ev, 0))
        else {
            return;
        };
        if hi <= lo || lo.abs_diff(hi) > 128 {
            return;
        }
        for i in lo..hi {
            self.env.insert(b.id, V::Int(i));
            self.fact(body, ev, d + 1);
            self.env.remove(&b.id);
            if self.conflict || ev.fuel == 0 {
                break;
            }
        }
    }
}

fn range_body<'a>(b: &Bv, p: &'a Term) -> Option<(&'a Term, &'a Term, &'a Term)> {
    let (guard, tail) = match p {
        Term::Infix(Op::Imp, g, p) => (g, p),
        Term::Ite(g, p, e)
        | Term::CIte(Carrier::Prop, g, p, e)
        | Term::Dite(_, g, p, e)
        | Term::CDite(Carrier::Prop, _, g, p, e)
            if e.as_ref() == &Term::True =>
        {
            (g, p)
        }
        _ => return None,
    };
    let (lo, hi, body) = match (guard.as_ref(), tail.as_ref()) {
        (Term::Infix(Op::And, lo, hi), body) => (lo.as_ref(), hi.as_ref(), body),
        (lo, Term::Infix(Op::Imp, hi, body)) => (lo, hi.as_ref(), body.as_ref()),
        _ => return None,
    };
    bounded_range(b, lo, hi, body)
}

fn bounded_range<'a>(
    b: &Bv,
    lo: &'a Term,
    hi: &'a Term,
    body: &'a Term,
) -> Option<(&'a Term, &'a Term, &'a Term)> {
    // Only instantiate indices inside both original comparisons.
    let (Term::Infix(Op::Le, l, x), Term::Infix(Op::Lt, y, h)) = (lo, hi) else {
        return None;
    };
    (x.as_ref() == &b.var() && y.as_ref() == &b.var()).then_some((l.as_ref(), h.as_ref(), body))
}

// Evaluate only the equalities needed by the conclusion first. A late assertion
// about a digest can otherwise exhaust the cache recalculating every earlier
// digest. Only an unconditional equality may supply an outer variable here.
fn equalities<'a>(t: &'a Term, map: &mut BTreeMap<Bid, Vec<&'a Term>>, depth: usize) {
    if depth >= 96 {
        return;
    }
    match t {
        Term::Infix(Op::And, a, b) => {
            equalities(a, map, depth + 1);
            equalities(b, map, depth + 1);
        }
        Term::Infix(Op::Eq, a, b) => {
            for (x, rhs) in [(a, b), (b, a)] {
                if let Term::Var(k) = x.as_ref() {
                    map.entry(*k).or_default().push(rhs);
                }
            }
        }
        _ => {}
    }
}
fn demand(
    t: &Term,
    sources: &BTreeMap<Bid, Vec<&Term>>,
    known: &mut Known,
    ev: &mut Eval,
    active: &mut BTreeSet<Bid>,
    budget: &mut usize,
) -> Option<V> {
    loop {
        *budget = budget.checked_sub(1)?;
        if let Some(v) = ev.run(t, &mut known.env) {
            return Some(v);
        }
        let id = ev.missing?;
        if ev.fuel == 0
            || active.len() >= 64
            || !known.outer.contains_key(&id)
            || known.env.contains_key(&id)
            || !active.insert(id)
        {
            return None;
        }
        if let Some(choices) = sources.get(&id) {
            for rhs in choices {
                if let Some(v) = demand(rhs, sources, known, ev, active, budget) {
                    known.assign(id, v);
                    if known.env.contains_key(&id) {
                        break;
                    }
                }
            }
        }
        active.remove(&id);
        if !known.env.contains_key(&id) {
            return None;
        }
    }
}

pub(super) fn reduce(bodies: &Bodies, g: &mut Goal, types: &Datatypes) -> bool {
    reduce_with(bodies, g, types, None)
}
pub(crate) fn reduce_encodings(
    defs: &crate::DefinitionBodies,
    bodies: &Bodies,
    g: &mut Goal,
    types: &Datatypes,
) -> bool {
    reduce_with(bodies, g, types, Some(defs))
}
fn reduce_with(
    bodies: &Bodies,
    g: &mut Goal,
    types: &Datatypes,
    schemas: Option<&crate::DefinitionBodies>,
) -> bool {
    if g.binders.is_empty() || g.hyps.is_empty() || g.hyps.len() > 1024 {
        return false;
    }
    let mut known = Known {
        branch_budget: 64,
        value_budget: 64,
        schemas,
        codecs: HashMap::new(),
        payloads: BTreeMap::new(),
        outer: g.binders.iter().map(|b| (b.bv.id, &b.carrier)).collect(),
        env: Env::new(),
        aliases: BTreeMap::new(),
        fields: BTreeMap::new(),
        projected_lists: BTreeMap::new(),
        integer_calls: HashMap::new(),
        lengths: BTreeMap::new(),
        cells: BTreeMap::new(),
        equal_lists: BTreeSet::new(),
        universals: Vec::new(),
        unfold_budget: 192,
        bounds: BTreeMap::new(),
        changed: false,
        conflict: false,
    };
    let mut ev = Eval {
        defs: bodies,
        types,
        fuel: 3_000_000,
        cache: HashMap::new(),
        cache_room: 350_000,
        deferred: false,
        request: None,
        missing: None,
    };
    let mut pending: Vec<_> = g.hyps.iter().map(|h| &h.term).collect();
    while let Some(t) = pending.pop() {
        match t {
            Term::Infix(Op::And, a, b) => pending.extend([a.as_ref(), b.as_ref()]),
            Term::Forall(..) if known.universals.len() < 128 => known.universals.push(t.clone()),
            _ => {}
        }
    }
    let mut sources = BTreeMap::new();
    for h in &g.hyps {
        equalities(&h.term, &mut sources, 0);
    }
    // Syntactic equality of two outer variables makes every observation of
    // either variable interchangeable. Only unconditional equalities occur
    // in this index, and the original type must agree.
    for (id, choices) in &sources {
        for rhs in choices {
            if let Term::Var(j) = rhs {
                if known.outer.get(id).is_some() && known.outer.get(id) == known.outer.get(j) {
                    let (a, b) = (known.root(*id), known.root(*j));
                    if a != b {
                        let (from, to) = (a.max(b), a.min(b));
                        for v in known.aliases.values_mut() {
                            if *v == from {
                                *v = to;
                            }
                        }
                        known.aliases.insert(from, to);
                    }
                }
            }
        }
    }
    ev.fuel = 12_000_000;
    ev.cache_room = 1_000_000;
    if let Some(V::Prop(true)) = demand(
        &g.claim,
        &sources,
        &mut known,
        &mut ev,
        &mut BTreeSet::new(),
        &mut 1024,
    ) {
        g.claim = Term::True;
        return true;
    }
    ev.fuel = 24_000_000;
    for _ in 0..8 {
        known.unfold_budget = 192;
        known.branch_budget = 64;
        known.value_budget = 64;
        known.changed = false;
        for h in &g.hyps {
            // A long sequence of calls can reuse the same declarations. Give
            // each contract a turn even when unfolding the first call used
            // the pass's allowance. All calls still share Eval's fuel limit.
            if schemas.is_some() {
                known.unfold_budget = 192;
            }
            known.fact(&h.term, &mut ev, 0);
            if known.conflict {
                g.claim = Term::True;
                return true;
            }
        }
        if known.schemas.is_some() {
            known.assemble_options();
        }
        if known.conflict {
            g.claim = Term::True;
            return true;
        }
        if !known.changed {
            break;
        }
    }
    if known.env.is_empty()
        && (schemas.is_none()
            || (known.fields.is_empty()
                && known.cells.is_empty()
                && known.lengths.is_empty()
                && known.payloads.is_empty()))
    {
        return false;
    }
    if let Some(V::Prop(result)) = known.read(&g.claim, &mut ev, 0) {
        g.claim = if result { Term::True } else { Term::False };
    } else {
        ev.fuel = ev.fuel.min(150_000);
        for h in &mut g.hyps {
            ev.rewrite(&mut h.term, &mut known.env, 0);
        }
        ev.rewrite(&mut g.claim, &mut known.env, 0);
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::term::{and, eq, imp, int, le, lt, seq_get, seq_len};
    use crate::{GoalBinder, Hyp};
    fn binder(x: &Bv, c: Carrier) -> GoalBinder {
        GoalBinder {
            bv: x.clone(),
            carrier: c,
            source: String::new(),
        }
    }
    fn h(term: Term) -> Hyp {
        Hyp {
            term,
            origin: String::new(),
        }
    }
    #[test]
    fn fallback_cannot_reconstruct_an_oversized_nested_update() {
        use crate::term::app;
        let arg = Bv::new("value");
        let row = app(Term::Const("List.replicate"), vec![nat(4096), int(0)]);
        let edit = app(
            Term::Const("Makoto.Seq.update"),
            vec![row.clone(), int(1), arg.var()],
        );
        // A row costs two nodes, a changed row costs five. Including
        // the outer list node these results cost 4096 and 4098.
        for (count, fits) in [(2046, true), (2047, false)] {
            let rows = app(Term::Const("List.replicate"), vec![nat(count), row.clone()]);
            let changed = app(
                Term::Const("Makoto.Seq.update"),
                vec![rows, int(0), edit.clone()],
            );
            let mut goal = Goal {
                binders: vec![binder(&arg, Carrier::Int)],
                hyps: vec![h(eq(arg.var(), int(7)))],
                claim: eq(seq_len(changed), int(count)),
            };
            crate::DefinitionBodies::default().evaluate_context(&mut goal);
            assert_eq!(goal.claim == Term::True, fits);
            assert_ne!(goal.claim, Term::False);
        }
    }

    #[test]
    fn an_arm_whose_name_is_in_use_selects_no_later_arm() {
        let (o, used) = (Bv::new("o"), Bv::new("b"));
        let (defs, three) = (crate::DefinitionBodies::default(), eq(used.var(), int(3)));
        for (name, body, rest, holds) in [
            (used.clone(), Term::True, three.clone(), false),
            (Bv::new("c"), Term::True, three.clone(), false),
            (Bv::new("c"), three.clone(), Term::True, true),
        ] {
            let some = crate::term::app(Term::Const("some"), vec![int(5)]);
            let arms = vec![(Pat::Some(Some(name)), body), (Pat::Wild, rest)];
            let goal = Goal {
                binders: vec![
                    binder(&o, Carrier::Option(Box::new(Carrier::Int))),
                    binder(&used, Carrier::Int),
                ],
                hyps: vec![
                    h(eq(o.var(), some)),
                    h(Term::Match(Box::new(o.var()), arms)),
                ],
                claim: three.clone(),
            };
            for evaluate in [
                crate::DefinitionBodies::evaluate_context,
                crate::DefinitionBodies::evaluate_encodings,
            ] {
                let mut g = goal.clone();
                evaluate(&defs, &mut g);
                assert_eq!(g.claim == Term::True, holds, "{:?}", goal.hyps);
            }
        }
    }

    #[test]
    fn a_partial_sequence_determines_exactly_its_observed_slice() {
        let xs = Bv::new("xs");
        let defs = crate::DefinitionBodies::default();
        for (lo, hi, values, accepted) in [
            (1, 3, vec![7, 8], true),
            (1, 3, vec![8, 7], false),
            (0, 3, vec![0, 7, 8], false),
            (3, 1, vec![], true),
            (8, 12, vec![], true),
        ] {
            let mut g = Goal {
                binders: vec![binder(&xs, Carrier::List(Box::new(Carrier::Int)))],
                hyps: vec![
                    h(eq(seq_len(xs.var()), int(4))),
                    h(eq(seq_get(xs.var(), int(1)), int(7))),
                    h(eq(seq_get(xs.var(), int(2)), int(8))),
                ],
                claim: eq(
                    crate::term::app(
                        Term::Const("Makoto.Seq.subrange"),
                        vec![xs.var(), int(lo), int(hi)],
                    ),
                    Term::ListLit(Carrier::Int, values.into_iter().map(int).collect()),
                ),
            };
            defs.evaluate_encodings(&mut g);
            assert_eq!(g.claim == Term::True, accepted, "slice {lo}..{hi}");
        }
    }
    #[test]
    fn slice_length_and_an_individual_read_do_not_require_all_cells() {
        let xs = Bv::new("xs");
        let sub = crate::term::app(
            Term::Const("Makoto.Seq.subrange"),
            vec![xs.var(), int(2), int(10)],
        );
        let defs = crate::DefinitionBodies::default();
        for (claim, want) in [
            (eq(seq_len(sub.clone()), int(3)), true),
            (eq(seq_len(sub.clone()), int(8)), false),
            (eq(seq_get(sub.clone(), int(1)), int(44)), true),
            (eq(seq_get(sub.clone(), int(0)), int(44)), false),
        ] {
            let mut g = Goal {
                binders: vec![binder(&xs, Carrier::List(Box::new(Carrier::Int)))],
                hyps: vec![
                    h(eq(seq_len(xs.var()), int(5))),
                    h(eq(seq_get(xs.var(), int(3)), int(44))),
                ],
                claim,
            };
            defs.evaluate_encodings(&mut g);
            assert_eq!(g.claim == Term::True, want);
        }
    }
    #[test]
    fn a_forced_boolean_return_keeps_the_correct_conditional_arm() {
        let (a, b) = (Bv::new("a"), Bv::new("b"));
        let a_true = eq(a.var(), Term::BTrue);
        let b_true = eq(b.var(), Term::BTrue);
        let short = Term::CIte(
            Carrier::Prop,
            Box::new(a_true.clone()),
            Box::new(Term::True),
            Box::new(b_true.clone()),
        );
        let defs = crate::DefinitionBodies::default();
        for (claim, accepted) in [
            (crate::term::not(a_true.clone()), true),
            (crate::term::not(b_true.clone()), true),
            (a_true.clone(), false),
        ] {
            let mut g = Goal {
                binders: vec![binder(&a, Carrier::Bool), binder(&b, Carrier::Bool)],
                hyps: vec![h(crate::term::not(short.clone()))],
                claim,
            };
            defs.evaluate_encodings(&mut g);
            assert_eq!(g.claim == Term::True, accepted);
        }
        let mut g = Goal {
            binders: vec![binder(&a, Carrier::Bool), binder(&b, Carrier::Bool)],
            hyps: vec![h(short)],
            claim: a_true,
        };
        defs.evaluate_encodings(&mut g);
        assert_ne!(g.claim, Term::True);
    }
    #[test]
    fn a_rejecting_conditional_exposes_the_required_buffer_contents() {
        let xs = Bv::new("out");
        let cell = eq(seq_get(xs.var(), int(0)), int(78));
        let rejected = crate::term::not(cell.clone());
        for (otherwise, accepted) in [(Term::False, true), (Term::True, false)] {
            let mut g = Goal {
                binders: vec![binder(&xs, Carrier::List(Box::new(Carrier::Int)))],
                hyps: vec![
                    h(eq(seq_len(xs.var()), int(1))),
                    h(imp(rejected.clone(), otherwise)),
                ],
                claim: cell.clone(),
            };
            crate::DefinitionBodies::default().evaluate_encodings(&mut g);
            assert_eq!(g.claim == Term::True, accepted);
        }
    }

    #[test]
    fn guarded_and_partial_cell_facts_cannot_determine_an_output() {
        let xs = Bv::new("xs");
        let x = Bv::new("x");
        let j = Bv::new("x");
        let c = Carrier::List(Box::new(Carrier::Int));
        let want = Term::ListLit(Carrier::Int, vec![int(7), int(7)]);
        let mut g = Goal {
            binders: vec![binder(&xs, c), binder(&x, Carrier::Int)],
            hyps: vec![
                h(eq(seq_len(xs.var()), int(2))),
                h(imp(
                    eq(x.var(), int(9)),
                    eq(seq_get(xs.var(), int(1)), int(7)),
                )),
                h(eq(seq_get(xs.var(), int(0)), int(7))),
            ],
            claim: eq(xs.var(), want),
        };
        reduce(&Bodies::default(), &mut g, &Datatypes::default());
        assert_ne!(g.claim, Term::True);
        let mut good = g.clone();
        good.hyps.push(h(Term::Forall(
            j.clone(),
            Carrier::Int,
            Box::new(imp(
                and(le(int(0), j.var()), lt(j.var(), int(2))),
                eq(seq_get(xs.var(), j.var()), int(7)),
            )),
        )));
        assert!(reduce(&Bodies::default(), &mut good, &Datatypes::default()));
        assert_eq!(good.claim, Term::True);
        g.hyps.push(h(eq(seq_get(xs.var(), int(1)), int(4))));
        reduce(&Bodies::default(), &mut g, &Datatypes::default());
        assert_eq!(g.claim, Term::False);
    }
    #[test]
    fn true_short_circuit_with_false_default_requires_its_guard() {
        let cell = Bv::new("byte");
        let mut g = Goal {
            binders: vec![binder(&cell, Carrier::Int)],
            hyps: vec![h(Term::CIte(
                Carrier::Prop,
                Box::new(eq(cell.var(), int(7))),
                Box::new(Term::True),
                Box::new(Term::False),
            ))],
            claim: eq(cell.var(), int(7)),
        };
        let mut wrong = g.clone();
        if let Term::CIte(_, _, _, other) = &mut wrong.hyps[0].term {
            **other = Term::True;
        }
        reduce(&Bodies::default(), &mut wrong, &Datatypes::default());
        assert_ne!(wrong.claim, Term::True);
        assert!(reduce(&Bodies::default(), &mut g, &Datatypes::default()));
        assert_eq!(g.claim, Term::True);
    }

    #[test]
    fn digit_inversion_requires_the_actual_byte_range() {
        use crate::term::infix;
        let a = Bv::new("bytes");
        let alias = Bv::new("output");
        let i = Bv::new("i");
        let cell = |n| seq_get(a.var(), int(n));
        let list = Carrier::List(Box::new(Carrier::Int));
        let mut g = Goal {
            binders: vec![binder(&a, list.clone()), binder(&alias, list)],
            hyps: vec![
                h(eq(seq_len(a.var()), int(2))),
                h(eq(a.var(), alias.var())),
                h(eq(
                    infix(Op::Add, cell(0), infix(Op::Mul, int(256), cell(1))),
                    int(33059),
                )),
            ],
            claim: eq(
                alias.var(),
                Term::ListLit(Carrier::Int, vec![int(35), int(129)]),
            ),
        };
        let mut unknown = g.clone();
        reduce(&Bodies::default(), &mut unknown, &Datatypes::default());
        assert_ne!(unknown.claim, Term::True); // 291 + 256*128 is another solution.
        g.hyps.push(h(Term::Forall(
            i.clone(),
            Carrier::Int,
            Box::new(imp(
                and(le(int(0), i.var()), lt(i.var(), seq_len(alias.var()))),
                and(
                    le(int(0), seq_get(alias.var(), i.var())),
                    le(seq_get(alias.var(), i.var()), int(255)),
                ),
            )),
        )));
        assert!(reduce(&Bodies::default(), &mut g, &Datatypes::default()));
        assert_eq!(g.claim, Term::True);
    }
}
