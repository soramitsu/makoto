//! Operations on the exact datatypes emitted for this program. A fresh field
//! or tag denotes that component of one outer value. Opaque applications may
//! share a fresh result for an identical call, with guarded congruence facts
//! for observed calls with small differing arguments.
use std::collections::{BTreeMap, HashMap};
use ukehi::term::{and, conj, eq, imp, int, le, lt, not, Bid, Bv, Carrier, Op, Pat, Term};
use ukehi::{DefinitionBodies, Goal, GoalBinder, Hyp};

const LIMIT: &str = "native proof limit: datatype observations";
const MAX_FRESH: usize = 160;
const MAX_DEPTH: usize = 192;
const MAX_VISITS: usize = 131_072;
type R<T> = Result<T, String>;

struct Pass<'a> {
    defs: &'a DefinitionBodies,
    relational: bool,
    keep_predicates: bool,
    vars: BTreeMap<Bid, Carrier>,
    locals: BTreeMap<Bid, Carrier>,
    replacements: BTreeMap<Bid, Term>,
    fields: HashMap<(Bid, String), Bv>,
    tags: HashMap<Bid, Bv>,
    options: HashMap<Bid, (Bv, Bv)>,
    calls: HashMap<Term, Bv>,
    observed: Vec<(Term, Bv)>,
    congruences: usize,
    new: Vec<GoalBinder>,
    facts: Vec<Hyp>,
    work: usize,
}

impl Pass<'_> {
    fn spend(&mut self, n: usize) -> R<()> {
        self.work = self.work.checked_sub(n).ok_or(LIMIT)?;
        Ok(())
    }

    // An eligible copied term contains no binder and only outer variables.
    fn small(&self, t: &Term, left: &mut usize) -> bool {
        if *left == 0 {
            return false;
        }
        *left -= 1;
        let mut child = |x: &Term| self.small(x, left);
        match t {
            Term::Var(i) => self.vars.contains_key(i) && !self.locals.contains_key(i),
            Term::Const(_)
            | Term::SpecFn { .. }
            | Term::Ctor { .. }
            | Term::NoneLit(_)
            | Term::Int(_)
            | Term::Nat(_)
            | Term::True
            | Term::False
            | Term::BTrue
            | Term::BFalse
            | Term::Unit => true,
            Term::App(f, xs) => child(f) && xs.iter().all(child),
            Term::Infix(_, a, b) | Term::StructUpdate(a, _, b) => child(a) && child(b),
            Term::Not(x) | Term::BNot(x) | Term::Neg(x) | Term::Proj(x, _) => child(x),
            Term::Ite(c, a, b) | Term::CIte(_, c, a, b) => child(c) && child(a) && child(b),
            Term::StructLit(_, fs) => fs.iter().all(|(_, v)| child(v)),
            Term::ListLit(_, xs) => xs.iter().all(child),
            _ => false,
        }
    }

    fn copy(&mut self, t: &Term) -> R<Option<Term>> {
        let mut left = 256;
        if !self.small(t, &mut left) {
            return Ok(None);
        }
        self.spend(256 - left)?;
        Ok(Some(t.clone()))
    }

    fn sort(&self, t: &Term, depth: usize) -> Option<Carrier> {
        if depth > 32 {
            return None;
        }
        let ty = |x: &Term| self.sort(x, depth + 1);
        Some(match t {
            Term::Var(id) => self.locals.get(id).or_else(|| self.vars.get(id))?.clone(),
            Term::Int(_) | Term::Neg(_) => Carrier::Int,
            Term::BTrue | Term::BFalse | Term::BNot(_) => Carrier::Bool,
            Term::True | Term::False | Term::Forall(..) | Term::Exists(..) | Term::Not(_) => {
                Carrier::Prop
            }
            Term::Unit => Carrier::Unit,
            Term::NoneLit(c) => Carrier::Option(Box::new(c.clone())),
            Term::Ctor {
                module,
                ty,
                variant,
            } => {
                let c = Carrier::Named {
                    module: module.clone(),
                    name: ty.clone(),
                };
                self.defs
                    .datatypes()
                    .variants(&c)?
                    .iter()
                    .any(|v| v == variant)
                    .then_some(c)?
            }
            Term::Infix(Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Mod, _, _) => Carrier::Int,
            Term::Infix(_, _, _) => Carrier::Prop,
            Term::ListLit(c, _) => Carrier::List(Box::new(c.clone())),
            Term::StructLit(c, fs) => {
                let declared = self.defs.datatypes().fields(c)?;
                if fs.len() != declared.len()
                    || !fs.iter().zip(declared).all(|((f, _), (name, _))| f == name)
                {
                    return None;
                }
                c.clone()
            }
            Term::Proj(s, f) => self
                .defs
                .datatypes()
                .fields(&ty(s)?)?
                .iter()
                .find(|(n, _)| n == f)?
                .1
                .clone(),
            Term::StructUpdate(s, f, _) => {
                let c = ty(s)?;
                self.defs
                    .datatypes()
                    .fields(&c)?
                    .iter()
                    .any(|(n, _)| n == f)
                    .then_some(c)?
            }
            Term::App(f, args) => match (&**f, args.as_slice()) {
                (Term::SpecFn { module, name }, _) => {
                    let (params, result) = self.defs.datatypes().signature(module, name)?;
                    if params.len() != args.len() {
                        return None;
                    }
                    result.clone()
                }
                (Term::Const("some"), [v]) => Carrier::Option(Box::new(ty(v)?)),
                (Term::Const("List.replicate"), [Term::Nat(_), v]) => {
                    Carrier::List(Box::new(ty(v)?))
                }
                (Term::Const("Makoto.Seq.get"), [s, _]) => {
                    let Carrier::List(elem) = ty(s)? else {
                        return None;
                    };
                    *elem
                }
                (Term::Const("decide" | "Makoto.toBool" | "Option.isSome"), [_]) => Carrier::Bool,
                (Term::Const("Makoto.Seq.len"), [_]) => Carrier::Int,
                (Term::Const("Makoto.Seq.update" | "Makoto.Seq.subrange"), [s, _, _])
                | (Term::Const("Makoto.Seq.push" | "Makoto.Seq.concat"), [s, _]) => ty(s)?,
                _ => return None,
            },
            Term::CIte(c, ..) | Term::CDite(c, ..) => c.clone(),
            Term::Ite(_, a, b) => {
                let c = ty(a)?;
                (c == ty(b)?).then_some(c)?
            }
            _ => return None,
        })
    }

    fn fresh(&mut self, label: &str, carrier: Carrier) -> R<Bv> {
        if self.new.len() >= MAX_FRESH {
            return Err(LIMIT.into());
        }
        let bv = Bv::new(label);
        if self.vars.insert(bv.id, carrier.clone()).is_some() || self.locals.contains_key(&bv.id) {
            return Err("fresh observation collides with an existing binder".into());
        }
        self.new.push(GoalBinder {
            bv: bv.clone(),
            carrier,
            source: label.into(),
        });
        Ok(bv)
    }

    fn field(&mut self, s: &Term, f: &str, c: &Carrier) -> R<Option<Term>> {
        let Some(components) = self.defs.datatypes().fields(c) else {
            return Ok(None);
        };
        let Some((_, result)) = components.iter().find(|(k, _)| k == f) else {
            return Ok(None);
        };
        match s {
            Term::Var(id) if self.vars.get(id) == Some(c) && !self.locals.contains_key(id) => {
                let key = (*id, f.to_owned());
                if let Some(b) = self.fields.get(&key) {
                    return Ok(Some(b.var()));
                }
                let b = self.fresh("record_field", result.clone())?;
                self.fields.insert(key, b.clone());
                Ok(Some(b.var()))
            }
            Term::StructLit(_, fields) => {
                Ok(fields.iter().find(|(k, _)| k == f).and_then(|(_, v)| {
                    // If the literal is large the projection rewrite below can
                    // move its selected field directly without this copy.
                    self.small(v, &mut 256).then(|| v.clone())
                }))
            }
            Term::Ite(cond, a, b) | Term::CIte(_, cond, a, b) => {
                if let Some(cond) = self.copy(cond)? {
                    if let (Some(a), Some(b)) = (self.field(a, f, c)?, self.field(b, f, c)?) {
                        return Ok(Some(Term::CIte(
                            result.clone(),
                            Box::new(cond),
                            Box::new(a),
                            Box::new(b),
                        )));
                    }
                }
                Ok(None)
            }
            Term::StructUpdate(_, k, v) if k == f => self.copy(v),
            Term::StructUpdate(base, _, _) => self.field(base, f, c),
            _ => Ok(None),
        }
    }

    fn tag(&mut self, t: &Term, c: &Carrier) -> R<Option<Term>> {
        let Some(variants) = self.defs.datatypes().variants(c) else {
            return Ok(None);
        };
        let n = variants.len();
        if n == 0 || n > 256 {
            return Ok(None);
        }
        match t {
            Term::Ctor { variant, .. } if self.sort(t, 0).as_ref() == Some(c) => {
                Ok(variants.iter().position(|v| v == variant).map(int))
            }
            Term::Var(id) if self.vars.get(id) == Some(c) && !self.locals.contains_key(id) => {
                if let Some(b) = self.tags.get(id) {
                    return Ok(Some(b.var()));
                }
                let b = self.fresh("enum_variant", Carrier::Int)?;
                self.facts.push(Hyp {
                    origin: "fieldless enum range".into(),
                    term: and(le(int(0), b.var()), lt(b.var(), int(n))),
                });
                self.tags.insert(*id, b.clone());
                Ok(Some(b.var()))
            }
            _ => Ok(None),
        }
    }

    fn parts(&mut self, t: &Term, element: &Carrier) -> R<Option<(Term, Option<Term>)>> {
        match t {
            Term::NoneLit(c) if c == element => Ok(Some((Term::False, None))),
            Term::App(f, args) if matches!(f.as_ref(), Term::Const("some")) && args.len() == 1 => {
                Ok(self.copy(&args[0])?.map(|v| (Term::True, Some(v))))
            }
            Term::Var(id)
                if self.vars.get(id) == Some(&Carrier::Option(Box::new(element.clone())))
                    && !self.locals.contains_key(id) =>
            {
                if !self.options.contains_key(id) {
                    let tag = self.fresh("option_present", Carrier::Prop)?;
                    let payload = self.fresh("option_element", element.clone())?;
                    self.options.insert(*id, (tag, payload));
                }
                let (tag, payload) = &self.options[id];
                Ok(Some((tag.var(), Some(payload.var()))))
            }
            _ => Ok(None),
        }
    }

    fn equal(&mut self, l: &Term, r: &Term, depth: usize) -> R<Option<Term>> {
        if depth > 24 {
            return Err(LIMIT.into());
        }
        self.spend(1)?;
        let Some(c) = self.sort(l, 0) else {
            return Ok(None);
        };
        if self.sort(r, 0).as_ref() != Some(&c) {
            return Ok(None);
        }
        if matches!(c, Carrier::Named { .. } | Carrier::Option(_)) {
            for (case, other) in [(l, r), (r, l)] {
                if let Term::Ite(cond, a, b) | Term::CIte(_, cond, a, b) = case {
                    if let Some(cond) = self.copy(cond)? {
                        if let (Some(yes), Some(no)) = (
                            self.equal(a, other, depth + 1)?,
                            self.equal(b, other, depth + 1)?,
                        ) {
                            return Ok(Some(and(imp(cond.clone(), yes), imp(not(cond), no))));
                        }
                    }
                }
            }
        }
        if let Some(fs) = self.defs.datatypes().fields(&c) {
            if fs.len() > 64 {
                return Ok(None);
            }
            let mut parts = Vec::new();
            for (name, _) in fs {
                let (Some(a), Some(b)) = (self.field(l, name, &c)?, self.field(r, name, &c)?)
                else {
                    return Ok(None);
                };
                parts.push(self.equal(&a, &b, depth + 1)?.unwrap_or_else(|| eq(a, b)));
            }
            return Ok(Some(conj(parts)));
        }
        if self.defs.datatypes().variants(&c).is_some() {
            if let (Some(a), Some(b)) = (self.tag(l, &c)?, self.tag(r, &c)?) {
                return Ok(Some(eq(a, b)));
            }
        }
        if let Carrier::Option(elem) = c {
            if *elem == Carrier::Int {
                return Ok(None);
            }
            if let (Some((a, x)), Some((b, y))) = (self.parts(l, &elem)?, self.parts(r, &elem)?) {
                let tags = ukehi::term::infix(Op::Iff, a.clone(), b);
                return Ok(Some(match (x, y) {
                    (Some(x), Some(y)) => and(
                        tags,
                        imp(
                            a,
                            self.equal(&x, &y, depth + 1)?.unwrap_or_else(|| eq(x, y)),
                        ),
                    ),
                    _ => tags,
                }));
            }
        }
        Ok(None)
    }

    fn application(&mut self, call: &Term, result: &Carrier) -> R<Term> {
        if let Some(b) = self.calls.get(call) {
            return Ok(b.var());
        }
        let Term::App(head, args) = call else {
            unreachable!()
        };
        let b = self.fresh("spec_result", result.clone())?;
        let mut related = Vec::new();
        for (term, old) in self.observed.iter().rev() {
            if self.congruences + related.len() >= 24 || related.len() >= 3 {
                break;
            }
            let Term::App(other, xs) = term else { continue };
            if head != other || args.len() != xs.len() {
                continue;
            }
            let mut differences = Vec::new();
            for (a, c) in args.iter().zip(xs).filter(|(a, b)| a != b) {
                let max_differences = if self.relational { 4 } else { 1 };
                if differences.len() >= max_differences
                    || !self.small(a, &mut 32)
                    || !self.small(c, &mut 32)
                {
                    differences.clear();
                    break;
                }
                differences.push((a.clone(), c.clone()));
            }
            if !differences.is_empty() {
                related.push((differences, old.clone()));
            }
        }
        for (differences, old) in related {
            let mut guards = Vec::new();
            for (a, c) in differences {
                guards.push(self.equal(&a, &c, 0)?.unwrap_or_else(|| eq(a, c)));
            }
            let guard = conj(guards);
            let consequence = if *result == Carrier::Prop {
                ukehi::term::infix(Op::Iff, b.var(), old.var())
            } else {
                self.equal(&b.var(), &old.var(), 0)?
                    .unwrap_or_else(|| eq(b.var(), old.var()))
            };
            self.facts.push(Hyp {
                term: imp(guard, consequence),
                origin: "specification function congruence".into(),
            });
            self.congruences += 1;
        }
        self.calls.insert(call.clone(), b.clone());
        self.observed.push((call.clone(), b.clone()));
        Ok(b.var())
    }

    // For a fixed option O, (∀ x, O = some x → P x) holds exactly when
    // O is absent or P holds for its actual payload. The checked copy of the
    // fixed subject can never refer to x or to another local binder.
    fn payload_guard(
        &mut self,
        premise: &mut Term,
        b: &Bv,
        c: &Carrier,
        d: usize,
    ) -> R<Option<(Term, Option<Term>)>> {
        let Term::Infix(Op::Eq, a, z) = premise else {
            return Ok(None);
        };
        let bound_some = |t: &Term| {
            matches!(t, Term::App(f, xs)
            if matches!(f.as_ref(), Term::Const("some")) && matches!(xs.as_slice(), [Term::Var(i)] if *i == b.id))
        };
        let subject = if bound_some(z) {
            a
        } else if bound_some(a) {
            z
        } else {
            return Ok(None);
        };
        self.rewrite(subject, false, d)?;
        if self.sort(subject, 0) != Some(Carrier::Option(Box::new(c.clone())))
            || !self.small(subject, &mut 128)
        {
            return Ok(None);
        }
        self.parts(subject, c)
    }

    fn enter(&mut self, b: &Bv, c: &Carrier) -> R<()> {
        if self.vars.contains_key(&b.id) || self.locals.insert(b.id, c.clone()).is_some() {
            return Err("colliding datatype binder".into());
        }
        Ok(())
    }

    fn arm(
        &mut self,
        pat: &Pat,
        body: &mut Term,
        c: &Carrier,
        replacement: Option<Term>,
        prop: bool,
        d: usize,
    ) -> R<()> {
        if let Pat::Some(Some(b)) = pat {
            self.enter(b, c)?;
            if let Some(v) = replacement {
                self.replacements.insert(b.id, v);
            }
            self.rewrite(body, prop, d)?;
            self.locals.remove(&b.id);
            self.replacements.remove(&b.id);
        } else {
            self.rewrite(body, prop, d)?;
        }
        Ok(())
    }

    fn rewrite(&mut self, t: &mut Term, prop: bool, depth: usize) -> R<()> {
        self.spend(1)?;
        if depth > MAX_DEPTH {
            return Err(LIMIT.into());
        }
        let d = depth + 1;
        match t {
            Term::Var(id) => {
                if let Some(v) = self.replacements.get(id) {
                    *t = v.clone()
                }
            }
            Term::Forall(b, c, body)
                if *c != Carrier::Int && matches!(body.as_ref(), Term::Infix(Op::Imp, ..)) =>
            {
                self.enter(b, c)?;
                let Term::Infix(Op::Imp, premise, consequence) = body.as_mut() else {
                    unreachable!()
                };
                let replacement = match self.payload_guard(premise, b, c, d)? {
                    Some((Term::False, None)) => Some(Term::True),
                    Some((tag, Some(payload))) => {
                        self.replacements.insert(b.id, payload);
                        self.rewrite(consequence, true, d)?;
                        self.replacements.remove(&b.id);
                        let p = std::mem::replace(consequence.as_mut(), Term::True);
                        Some(if tag == Term::True { p } else { imp(tag, p) })
                    }
                    _ => {
                        self.rewrite(body, true, d)?;
                        None
                    }
                };
                self.locals.remove(&b.id);
                if let Some(p) = replacement {
                    *t = p;
                }
            }
            Term::Forall(b, c, body) | Term::Exists(b, c, body) => {
                self.enter(b, c)?;
                self.rewrite(body, true, d)?;
                self.locals.remove(&b.id);
            }
            Term::Let(b, c, v, body) => {
                self.rewrite(v, *c == Carrier::Prop, d)?;
                self.enter(b, c)?;
                self.rewrite(body, prop, d)?;
                self.locals.remove(&b.id);
            }
            Term::Infix(op, a, b) => {
                let logical = matches!(op, Op::And | Op::Or | Op::Imp | Op::Iff);
                self.rewrite(a, logical, d)?;
                self.rewrite(b, logical, d)?;
                if matches!(op, Op::Eq | Op::Ne) {
                    if let Some(converted) = self.equal(a, b, 0)? {
                        *t = if *op == Op::Ne {
                            not(converted)
                        } else {
                            converted
                        };
                    }
                }
            }
            Term::Not(a) => self.rewrite(a, true, d)?,
            Term::BNot(a) | Term::Neg(a) => self.rewrite(a, false, d)?,
            Term::Ite(c, a, b) | Term::CIte(_, c, a, b) => {
                self.rewrite(c, true, d)?;
                self.rewrite(a, prop, d)?;
                self.rewrite(b, prop, d)?;
                if prop && self.relational {
                    if let Some(other) = self.copy(c)? {
                        let guard = std::mem::replace(c.as_mut(), Term::True);
                        let yes = std::mem::replace(a.as_mut(), Term::True);
                        let no = std::mem::replace(b.as_mut(), Term::True);
                        *t = and(imp(guard, yes), imp(not(other), no));
                    }
                }
            }
            Term::StructLit(_, fs) => {
                for (_, v) in fs {
                    self.rewrite(v, false, d)?;
                }
            }
            Term::StructUpdate(s, _, v) => {
                self.rewrite(s, false, d)?;
                self.rewrite(v, false, d)?;
            }
            Term::Proj(s, f) => {
                self.rewrite(s, false, d)?;
                if let Some(c) = self.sort(s, 0) {
                    if let Term::StructLit(_, fs) = s.as_mut() {
                        if let Some((_, value)) = fs.iter_mut().find(|(k, _)| k == f) {
                            *t = std::mem::replace(value, Term::Unit);
                        }
                    } else if let Some(v) = self.field(s, f, &c)? {
                        *t = v;
                    }
                }
            }
            Term::ListLit(_, xs) => {
                for v in xs {
                    self.rewrite(v, false, d)?;
                }
            }
            Term::App(f, args) => {
                let logical = matches!(f.as_ref(), Term::Const("decide" | "Makoto.toBool"));
                for v in args.iter_mut() {
                    self.rewrite(v, logical, d)?;
                }
                if let (Term::Const("Option.isSome"), [subject]) = (f.as_ref(), args.as_slice()) {
                    if let Some(Carrier::Option(c)) = self.sort(subject, 0) {
                        if *c != Carrier::Int {
                            if let Some((tag, _)) = self.parts(subject, &c)? {
                                *t = ukehi::term::app1("decide", tag);
                                return Ok(());
                            }
                        }
                    }
                }
                if let Term::SpecFn { module, name } = f.as_ref() {
                    if !self.defs.guarded_sums().contains(module, name) {
                        if let Some((params, result)) =
                            self.defs.datatypes().signature(module, name)
                        {
                            if !(self.keep_predicates && *result == Carrier::Prop)
                                && params.len() == args.len()
                                && self.small(t, &mut 128)
                            {
                                *t = self.application(t, result)?;
                            }
                        }
                    }
                }
            }
            Term::Match(s, arms) => {
                self.rewrite(s, false, d)?;
                let sort = self.sort(s, 0);
                if let Some(Carrier::Option(c)) = sort.as_ref() {
                    // The separate integer option pass retains its full set of laws.
                    if **c != Carrier::Int {
                        let pair = match arms.as_slice() {
                            [(Pat::Some(_), _), (Pat::None | Pat::Wild, _)] => Some((0, 1)),
                            [(Pat::None, _), (Pat::Some(_) | Pat::Wild, _)] => Some((1, 0)),
                            _ => None,
                        };
                        if let (Some((yes, no)), Some((tag, value))) = (pair, self.parts(s, c)?) {
                            let mut branch = |i: usize, v: Option<Term>| -> R<Term> {
                                let (pat, body) = &mut arms[i];
                                self.arm(pat, body, c, v, prop, d)?;
                                Ok(std::mem::replace(body, Term::Unit))
                            };
                            *t = match tag {
                                Term::True => branch(yes, value)?,
                                Term::False => branch(no, None)?,
                                _ => {
                                    let a = branch(yes, value)?;
                                    let b = branch(no, None)?;
                                    if prop {
                                        and(imp(tag.clone(), a), imp(not(tag), b))
                                    } else {
                                        Term::Ite(Box::new(tag), Box::new(a), Box::new(b))
                                    }
                                }
                            };
                            return Ok(());
                        }
                    }
                    for (pat, b) in arms {
                        self.arm(pat, b, c, None, prop, d)?
                    }
                } else if let Some(c) = sort.as_ref() {
                    if let Some(variants) = self.defs.datatypes().variants(c) {
                        if let Some(tag) = self.tag(s, c)? {
                            let mut seen = vec![false; variants.len()];
                            let mut cases = Vec::new();
                            for (i, (pat, _)) in arms.iter().enumerate() {
                                match pat {
                                    Pat::Ctor {
                                        module,
                                        ty,
                                        variant,
                                    } if c
                                        == &(Carrier::Named {
                                            module: module.clone(),
                                            name: ty.clone(),
                                        }) =>
                                    {
                                        let Some(j) = variants.iter().position(|v| v == variant)
                                        else {
                                            return Ok(());
                                        };
                                        if seen[j] {
                                            return Ok(());
                                        }
                                        seen[j] = true;
                                        cases.push((i, Some(j)));
                                    }
                                    Pat::Wild if i + 1 == arms.len() => {
                                        seen.fill(true);
                                        cases.push((i, None));
                                    }
                                    _ => return Ok(()),
                                }
                            }
                            if !seen.iter().all(|&b| b) || cases.is_empty() {
                                return Ok(());
                            }
                            let mut rest = None;
                            for (i, idx) in cases.into_iter().rev() {
                                let (_, b) = &mut arms[i];
                                self.rewrite(b, prop, d)?;
                                let v = std::mem::replace(b, Term::Unit);
                                rest = Some(if let (Some(other), Some(j)) = (rest, idx) {
                                    let guard = eq(tag.clone(), int(j));
                                    if prop {
                                        and(imp(guard.clone(), v), imp(not(guard), other))
                                    } else {
                                        Term::Ite(Box::new(guard), Box::new(v), Box::new(other))
                                    }
                                } else {
                                    v
                                });
                            }
                            if let Some(v) = rest {
                                *t = v;
                            }
                        }
                    }
                }
            }
            _ => {}
        }
        Ok(())
    }
}

pub(super) fn normalize(goal: &mut Goal, defs: &DefinitionBodies) -> R<()> {
    normalize_with(goal, defs, false, false)
}

/// Retain predicates whose frame conditions may be instantiated later.
pub(super) fn frame_fields(goal: &mut Goal, defs: &DefinitionBodies) -> R<()> {
    normalize_with(goal, defs, false, true)
}

fn normalize_with(
    goal: &mut Goal,
    defs: &DefinitionBodies,
    relational: bool,
    keep_predicates: bool,
) -> R<()> {
    let mut pass = Pass {
        defs,
        relational,
        keep_predicates,
        vars: goal
            .binders
            .iter()
            .map(|b| (b.bv.id, b.carrier.clone()))
            .collect(),
        locals: BTreeMap::new(),
        replacements: BTreeMap::new(),
        fields: HashMap::new(),
        tags: HashMap::new(),
        options: HashMap::new(),
        calls: HashMap::new(),
        observed: Vec::new(),
        congruences: 0,
        new: Vec::new(),
        facts: Vec::new(),
        work: MAX_VISITS,
    };
    if pass.vars.len() != goal.binders.len() {
        return Err("duplicate datatype binder".into());
    }
    for h in &mut goal.hyps {
        pass.rewrite(&mut h.term, true, 0)?;
    }
    pass.rewrite(&mut goal.claim, true, 0)?;
    goal.binders.extend(pass.new);
    goal.hyps.extend(pass.facts);
    Ok(())
}

/// A separate translation keeps nested specification calls available as
/// deterministic functions. Process option matches before assigning each
/// observable, fully instantiated call its result.
pub(super) fn relational(goal: &Goal, defs: &DefinitionBodies) -> R<Goal> {
    let result = relational_context(goal.clone(), defs);
    if result.is_err() && goal.hyps.len() > 24 {
        // Splitting contracts can exhaust the finite datatype observations
        // even when most old premises are unrelated to the current claim.
        let mut g = goal.clone();
        super::premises::select(&mut g, 24, 24)?;
        return relational_context(g, defs);
    }
    result
}

fn relational_context(mut g: Goal, defs: &DefinitionBodies) -> R<Goal> {
    if let Some(body) = defs.unfold_head(&g.claim)? {
        g.claim = body;
    }
    super::context::simplify(&mut g)?;
    // Conjunctive contexts can grow during simplification. Preserve the
    // option pass's limit by keeping only whole premises when necessary.
    if g.hyps.len() > 128 {
        super::premises::focus(&mut g)?;
    }
    super::options::simplify(&mut g)?;
    // Option selection and SSA aliases expose calls with fully known
    // arguments in modular postconditions. Compute those before abstraction.
    defs.compute(&mut g);
    normalize_with(&mut g, defs, true, false)?;
    Ok(g)
}

#[cfg(test)]
mod tests {
    use super::*;
    use makoto_core::Ty;
    use makoto_validate::build::{s_int, ProgramBuilder, SpecFnBuilder};
    use ukehi::term::{app, app1, infix};

    fn ty(name: &str) -> Carrier {
        Carrier::Named {
            module: "test".into(),
            name: name.into(),
        }
    }
    fn definitions() -> DefinitionBodies {
        let mut p = ProgramBuilder::new("records");
        p.add_struct(
            "test",
            "Pair",
            &[("x", Ty::MathInt), ("y", Ty::MathInt)],
            false,
        );
        p.add_enum("test", "Side", &["Left", "Right"]);
        let mut f = SpecFnBuilder::new("test", "opaque", Ty::MathInt);
        f.param("x", Ty::MathInt);
        p.add_spec_fn(f.finish(None, s_int(0)));
        let mut g = SpecFnBuilder::new("test", "add_pair", Ty::MathInt);
        let x = g.param("x", Ty::MathInt);
        let y = g.param("y", Ty::MathInt);
        let value = makoto_validate::build::s_add(g.var(x), g.var(y));
        p.add_spec_fn(g.finish(None, value));
        DefinitionBodies::from_program(&p.finish()).unwrap()
    }
    fn pair(x: Term, y: Term) -> Term {
        Term::StructLit(ty("Pair"), vec![("f_x".into(), x), ("f_y".into(), y)])
    }
    fn proj(v: Term, field: &str) -> Term {
        Term::Proj(Box::new(v), field.into())
    }
    fn goal(binders: &[(&Bv, Carrier)], hyps: Vec<Term>, claim: Term) -> Goal {
        Goal {
            binders: binders
                .iter()
                .map(|(b, c)| GoalBinder {
                    bv: (*b).clone(),
                    carrier: c.clone(),
                    source: String::new(),
                })
                .collect(),
            hyps: hyps
                .into_iter()
                .map(|term| Hyp {
                    origin: String::new(),
                    term,
                })
                .collect(),
            claim,
        }
    }
    fn proves(mut g: Goal) -> bool {
        normalize(&mut g, &definitions()).unwrap();
        super::super::closed::simplify(&mut g).unwrap();
        super::super::lower::lower(&g).is_ok_and(|branches| {
            branches.iter().all(|rows| {
                super::super::search::refute(rows)
                    .is_some_and(|w| super::super::kernel::check(rows, &w).unwrap())
            })
        })
    }

    #[test]
    fn projections_track_their_exact_record_and_updates_preserve_other_fields() {
        let a = Bv::new("a");
        let b = Bv::new("a");
        let vars = [(&a, ty("Pair")), (&b, ty("Pair"))];
        let changed = Term::StructUpdate(Box::new(a.var()), "f_x".into(), Box::new(int(8)));
        assert!(proves(goal(
            &vars,
            vec![],
            eq(proj(changed.clone(), "f_x"), int(8))
        )));
        assert!(proves(goal(
            &vars,
            vec![],
            eq(proj(changed, "f_y"), proj(a.var(), "f_y"))
        )));
        assert!(!proves(goal(
            &vars,
            vec![],
            eq(proj(a.var(), "f_x"), proj(b.var(), "f_x"))
        )));
        let one_x = eq(proj(a.var(), "f_x"), proj(b.var(), "f_x"));
        assert!(!proves(goal(&vars, vec![one_x], eq(a.var(), b.var()))));
        let diff = eq(pair(int(7), int(0)), pair(int(7), int(1)));
        assert!(!proves(goal(&[], vec![], diff)));
    }

    #[test]
    fn enum_matches_use_only_declared_variants_and_keep_the_default_branch() {
        let x = Bv::new("x");
        let vars = [(&x, ty("Side"))];
        let ctor = |name: &str| Term::Ctor {
            module: "test".into(),
            ty: "Side".into(),
            variant: name.into(),
        };
        let pat = Pat::Ctor {
            module: "test".into(),
            ty: "Side".into(),
            variant: "Left".into(),
        };
        let matched = Term::Match(
            Box::new(x.var()),
            vec![(pat, Term::True), (Pat::Wild, Term::False)],
        );
        assert!(proves(goal(
            &vars,
            vec![eq(x.var(), ctor("Left"))],
            matched.clone()
        )));
        assert!(!proves(goal(
            &vars,
            vec![eq(x.var(), ctor("Right"))],
            matched
        )));
        assert!(proves(goal(
            &vars,
            vec![],
            infix(
                Op::Or,
                eq(x.var(), ctor("Left")),
                eq(x.var(), ctor("Right"))
            )
        )));
    }

    #[test]
    fn option_record_match_keeps_presence_payload_and_scope() {
        let o = Bv::new("v");
        let p = Bv::new("v");
        let vars = [(&o, Carrier::Option(Box::new(ty("Pair"))))];
        let matched = Term::Match(
            Box::new(o.var()),
            vec![
                (
                    Pat::Some(Some(p.clone())),
                    eq(proj(p.var(), "f_y"), int(42)),
                ),
                (Pat::None, Term::False),
            ],
        );
        let some = |n| eq(o.var(), app1("some", pair(int(0), int(n))));
        assert!(proves(goal(&vars, vec![some(42)], matched.clone())));
        assert!(!proves(goal(&vars, vec![some(41)], matched.clone())));
        assert!(!proves(goal(
            &vars,
            vec![eq(o.var(), Term::NoneLit(ty("Pair")))],
            matched
        )));
    }

    #[test]
    fn quantified_record_payload_uses_presence_and_the_actual_payload() {
        let o = Bv::new("x");
        let p = Bv::new("x");
        let vars = [(&o, Carrier::Option(Box::new(ty("Pair"))))];
        let claim = Term::Forall(
            p.clone(),
            ty("Pair"),
            Box::new(imp(
                eq(app1("some", p.var()), o.var()),
                eq(proj(p.var(), "f_x"), int(7)),
            )),
        );
        assert!(proves(goal(
            &vars,
            vec![eq(o.var(), Term::NoneLit(ty("Pair")))],
            claim.clone()
        )));
        assert!(proves(goal(
            &vars,
            vec![eq(o.var(), app1("some", pair(int(7), int(0))))],
            claim.clone()
        )));
        assert!(!proves(goal(
            &vars,
            vec![eq(o.var(), app1("some", pair(int(8), int(0))))],
            claim
        )));
        let depends = Term::Forall(
            p.clone(),
            ty("Pair"),
            Box::new(imp(
                eq(app1("some", p.var()), app1("some", p.var())),
                eq(proj(p.var(), "f_x"), int(7)),
            )),
        );
        assert!(!proves(goal(&vars, vec![], depends)));
    }

    #[test]
    fn relational_congruence_needs_every_differing_argument() {
        let x = Bv::new("x");
        let y = Bv::new("y");
        let u = Bv::new("x");
        let v = Bv::new("y");
        let vars = [
            (&x, Carrier::Int),
            (&y, Carrier::Int),
            (&u, Carrier::Int),
            (&v, Carrier::Int),
        ];
        let f = |a, b| {
            app(
                Term::SpecFn {
                    module: "test".into(),
                    name: "add_pair".into(),
                },
                vec![a, b],
            )
        };
        let claim = eq(f(x.var(), y.var()), f(u.var(), v.var()));
        let verify = |hyps| {
            let mut g = goal(&vars, hyps, claim.clone());
            normalize_with(&mut g, &definitions(), true, false).unwrap();
            super::super::lower::lower(&g).unwrap().iter().all(|r| {
                super::super::search::refute(r)
                    .is_some_and(|w| super::super::kernel::check(r, &w).unwrap())
            })
        };
        assert!(verify(vec![eq(x.var(), u.var()), eq(y.var(), v.var())]));
        assert!(!verify(vec![
            eq(x.var(), u.var()),
            infix(Op::Ne, y.var(), v.var())
        ]));
        assert!(!verify(vec![
            infix(Op::Ne, x.var(), u.var()),
            eq(y.var(), v.var())
        ]));
    }

    #[test]
    fn opaque_results_share_only_identical_outer_applications() {
        let x = Bv::new("x");
        let f = |v| {
            app(
                Term::SpecFn {
                    module: "test".into(),
                    name: "opaque".into(),
                },
                vec![v],
            )
        };
        assert!(proves(goal(
            &[],
            vec![eq(f(int(1)), int(7))],
            eq(f(int(1)), int(7))
        )));
        assert!(!proves(goal(
            &[],
            vec![eq(f(int(1)), int(7))],
            eq(f(int(2)), int(7))
        )));
        let y = Bv::new("x");
        let vars = [(&x, Carrier::Int), (&y, Carrier::Int)];
        assert!(proves(goal(
            &vars,
            vec![eq(x.var(), y.var())],
            eq(f(x.var()), f(y.var()))
        )));
        assert!(!proves(goal(&vars, vec![], eq(f(x.var()), f(y.var())))));
        let mut inside = goal(
            &[],
            vec![],
            Term::Forall(x.clone(), Carrier::Int, Box::new(eq(f(x.var()), int(7)))),
        );
        let orig = inside.clone();
        normalize(&mut inside, &definitions()).unwrap();
        assert_eq!(inside, orig);
    }
}
