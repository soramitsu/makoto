//! An induction theorem is usable only when every generated step and the
//! strengthened caller goal replay. The induction leaves start with arbitrary
//! formal arguments and exactly the canonical declaration's domain. A smaller
//! call gets an IH only at an observed call site on its current return path.
//! Its own domain still has to hold before the IH supplies any result property.
use super::{learn, simplify_guard, small, Context, Fuel, Substitute, MAX_OBSERVATIONS, MAX_TERM};
use crate::ground::Body;
use crate::term::{eq, imp, infix, int, not, seq_len, Bid, Bv, Carrier, Op, Term};
use crate::{DefinitionBodies, Goal, GoalBinder, Hyp};
use makoto_base::Diagnostic;
use makoto_core::{Program, SpecFn, Ty};
use std::collections::{BTreeMap, BTreeSet, HashMap};

const LIMIT: &str = "native proof limit: recursive induction";
const MAX_LEAVES: usize = 16;
type R<T> = Result<T, String>;

#[derive(Debug, Clone, Default)]
pub(crate) struct Properties(BTreeMap<(String, String), Property>);
#[derive(Debug, Clone)]
struct Property {
    recursive: bool,
    id: Bid,
    simple: Term,
    full: Term,
}

impl Properties {
    pub(crate) fn insert(&mut self, p: &Program, f: &SpecFn) -> Result<(), Diagnostic> {
        let result = Bv::new("recResult");
        if !matches!(
            f.ret,
            Ty::Array(..) | Ty::Int(_) | Ty::BigUint | Ty::MathNat | Ty::Struct(_)
        ) {
            return Ok(());
        }
        let full = crate::render::wf(p, &f.ret, &result.var(), 0, f.span)?;
        if !full.is_true() {
            // Length alone is a wellformedness component for an array.
            // Every candidate property must be proved against the body.
            let simple = match f.ret {
                Ty::Array(_, n) => eq(seq_len(result.var()), int(n)),
                _ => full.clone(),
            };
            self.0.insert(
                (f.name.module.clone(), f.name.name.clone()),
                Property {
                    recursive: f.recursive,
                    id: result.id,
                    simple,
                    full,
                },
            );
        }
        Ok(())
    }
}

fn copy(t: &Term, env: &BTreeMap<Bid, Term>, outer: &BTreeSet<Bid>, fuel: &mut Fuel) -> R<Term> {
    Substitute {
        locals: BTreeSet::new(),
        fuel,
        env: env.clone(),
        forbidden: BTreeSet::new(),
        outer,
    }
    .copy(t, 0)
}
fn add_binder(g: &mut Goal, name: &str, sort: &Carrier) -> Term {
    let bv = Bv::new(name);
    let v = bv.var();
    g.binders.push(GoalBinder {
        bv,
        carrier: sort.clone(),
        source: "recursive induction".into(),
    });
    v
}
fn assume(g: &mut Goal, t: Term, source: &str) {
    g.hyps.push(Hyp {
        term: t,
        origin: source.into(),
    });
}
fn ids(g: &Goal) -> BTreeSet<Bid> {
    g.binders.iter().map(|b| b.bv.id).collect()
}
fn relation(k: &Carrier, a: Term, b: Term) -> Term {
    infix(if k == &Carrier::Prop { Op::Iff } else { Op::Eq }, a, b)
}

fn condition(t: &Term) -> Option<&Term> {
    match t {
        Term::Ite(c, ..) | Term::CIte(_, c, ..) => Some(c),
        _ => None,
    }
}

fn inspect<'a>(
    t: &'a Term,
    fuel: &mut Fuel,
    d: usize,
    test: &impl Fn(&Term) -> bool,
) -> R<Option<&'a Term>> {
    fuel.visit(d)?;
    if test(t) {
        return Ok(Some(t));
    }
    let mut child = |x| inspect(x, fuel, d + 1, test);
    match t {
        Term::Infix(_, a, b) | Term::StructUpdate(a, _, b) => {
            if let Some(v) = child(a)? {
                return Ok(Some(v));
            }
            return child(b);
        }
        Term::Ite(c, a, b) | Term::CIte(_, c, a, b) => {
            if let Some(v) = child(c)? {
                return Ok(Some(v));
            }
            if let Some(v) = child(a)? {
                return Ok(Some(v));
            }
            return child(b);
        }
        Term::Forall(_, _, a)
        | Term::Exists(_, _, a)
        | Term::Proj(a, _)
        | Term::Not(a)
        | Term::Neg(a)
        | Term::BNot(a) => return child(a),
        Term::StructLit(_, fields) => {
            for (_, v) in fields {
                if let Some(hit) = child(v)? {
                    return Ok(Some(hit));
                }
            }
        }
        Term::App(_, xs) | Term::ListLit(_, xs) => {
            for x in xs {
                if let Some(v) = child(x)? {
                    return Ok(Some(v));
                }
            }
        }
        _ => {}
    }
    Ok(None)
}
fn specialize(t: &mut Term, c: &Term, truth: bool, fuel: &mut Fuel, d: usize) -> R<()> {
    fuel.visit(d)?;
    match t {
        Term::Ite(cond, a, b) | Term::CIte(_, cond, a, b) if &**cond == c => {
            *t = *std::mem::replace(if truth { a } else { b }, Box::new(Term::Unit));
            specialize(t, c, truth, fuel, d + 1)?;
        }
        Term::Infix(_, a, b) | Term::StructUpdate(a, _, b) => {
            specialize(a, c, truth, fuel, d + 1)?;
            specialize(b, c, truth, fuel, d + 1)?;
        }
        Term::Ite(k, a, b) | Term::CIte(_, k, a, b) => {
            specialize(k, c, truth, fuel, d + 1)?;
            specialize(a, c, truth, fuel, d + 1)?;
            specialize(b, c, truth, fuel, d + 1)?;
        }
        Term::Forall(_, _, a)
        | Term::Exists(_, _, a)
        | Term::Proj(a, _)
        | Term::Not(a)
        | Term::Neg(a)
        | Term::BNot(a) => specialize(a, c, truth, fuel, d + 1)?,
        Term::StructLit(_, fields) => {
            for (_, x) in fields {
                specialize(x, c, truth, fuel, d + 1)?;
            }
        }
        Term::App(_, xs) | Term::ListLit(_, xs) => {
            for x in xs {
                specialize(x, c, truth, fuel, d + 1)?;
            }
        }
        _ => {}
    }
    Ok(())
}

struct Schema<'a> {
    module: &'a str,
    name: &'a str,
    declaration: &'a Body,
    recursive: bool,
    dom: &'a Term,
    property_binder: Bid,
    prop: &'a Term,
    prove_domains: bool,
}

impl Schema<'_> {
    fn prove(&self, body: &Term, fuel: &mut Fuel) -> R<Vec<Goal>> {
        let mut goal = Goal {
            binders: vec![],
            hyps: vec![],
            claim: Term::False,
        };
        let mut env = BTreeMap::new();
        for (id, k) in &self.declaration.params {
            env.insert(*id, add_binder(&mut goal, "parameter", k));
        }
        let domain = copy(self.dom, &env, &ids(&goal), fuel)?;
        assume(&mut goal, domain, "canonical declaration domain");
        let mut leaves = vec![];
        self.steps(body, goal, env, HashMap::new(), &mut leaves, fuel, 0)?;
        if leaves.is_empty() {
            return Err("no return paths in declaration".into());
        }
        Ok(leaves)
    }

    fn apply(
        &self,
        pass: &mut Context<'_>,
        caller: &mut Goal,
        observed: &[(Term, Term)],
        leaves: &mut Vec<Goal>,
    ) -> R<()> {
        for (call, value) in observed {
            let Term::App(f, args) = call else {
                unreachable!()
            };
            if !matches!(&**f,Term::SpecFn{module,name} if module==self.module && name==self.name) {
                continue;
            }
            let guard = self.domain(args, &pass.outer, &mut pass.fuel)?;
            let guard = simplify_guard(&pass.known, &mut pass.fuel, guard, 0)?;
            let p = self.property(value.clone(), &pass.outer, &mut pass.fuel)?;
            let mentioned = inspect(&caller.claim, &mut pass.fuel, 0, &|t| t == value)?.is_some();
            if self.prove_domains && mentioned && !guard.is_true() {
                if leaves.len() >= 60 {
                    return Err(LIMIT.into());
                }
                let mut side = caller.clone();
                side.claim = guard;
                leaves.push(side);
                assume(caller, p, "result after replay of its domain");
            } else if guard != Term::False {
                assume(
                    caller,
                    if guard.is_true() { p } else { imp(guard, p) },
                    "conditional result property",
                );
            }
        }
        Ok(())
    }

    fn earlier(
        &self,
        defs: &DefinitionBodies,
        goal: &Goal,
        extra: &mut Vec<Goal>,
        fuel: &mut Fuel,
    ) -> R<Goal> {
        let (mut pass, mut out) =
            Context::select(defs, goal, Some((self.module.into(), self.name.into())))?;
        fuel.0 = fuel
            .0
            .checked_sub(super::MAX_VISITS - pass.fuel.0)
            .ok_or(LIMIT)?;
        pass.fuel.0 = fuel.0;
        out.binders.extend(std::mem::take(&mut pass.fresh));
        let observed = std::mem::take(&mut pass.observed);
        self.apply(&mut pass, &mut out, &observed, extra)?;
        fuel.0 = pass.fuel.0;
        Ok(out)
    }

    fn domain(&self, xs: &[Term], outer: &BTreeSet<Bid>, fuel: &mut Fuel) -> R<Term> {
        if xs.len() != self.declaration.params.len() {
            return Err("recursive induction arity mismatch".into());
        }
        let env = self
            .declaration
            .params
            .iter()
            .map(|(i, _)| *i)
            .zip(xs.iter().cloned())
            .collect();
        copy(self.dom, &env, outer, fuel)
    }
    fn property(&self, v: Term, outer: &BTreeSet<Bid>, fuel: &mut Fuel) -> R<Term> {
        copy(
            self.prop,
            &BTreeMap::from([(self.property_binder, v)]),
            outer,
            fuel,
        )
    }

    // Only visit unconditional data subexpressions on the current path. A
    // call under a nested if, pattern, quantifier or binder is left alone.
    // In particular its IH is never lifted to the surrounding path.
    fn smaller(
        &self,
        t: &mut Term,
        g: &mut Goal,
        saved: &mut HashMap<Term, Term>,
        leaves: &mut Vec<Goal>,
        fuel: &mut Fuel,
        d: usize,
    ) -> R<()> {
        fuel.visit(d)?;
        if g.hyps.len() > 128 || g.binders.len() > 128 {
            return Err(LIMIT.into());
        }
        match t {
            Term::App(f, xs) => {
                for x in xs.iter_mut() {
                    self.smaller(x, g, saved, leaves, fuel, d + 1)?;
                }
                if !matches!(&**f,Term::SpecFn{module,name} if module==self.module && name==self.name)
                {
                    return Ok(());
                }
                if !self.recursive {
                    return Err("self call in a nonrecursive result theorem".into());
                }
                if let Some(v) = saved.get(t) {
                    *t = v.clone();
                    return Ok(());
                }
                if saved.len() >= MAX_OBSERVATIONS {
                    return Err(LIMIT.into());
                }
                let scope = ids(g);
                let mut left = MAX_TERM;
                if !small(t, &scope, &mut left) {
                    return Ok(());
                }
                let Term::App(_, args) = t else {
                    unreachable!()
                };
                let guard = self.domain(args, &scope, fuel)?;
                let mut known = vec![];
                for h in &g.hyps {
                    learn(&mut known, fuel, &h.term, 0)?;
                }
                let guard = simplify_guard(&known, fuel, guard, 0)?;
                if self.prove_domains && !guard.is_true() {
                    if leaves.len() >= MAX_LEAVES {
                        return Err(LIMIT.into());
                    }
                    let mut side = g.clone();
                    side.claim = guard.clone();
                    leaves.push(side);
                }
                let v = add_binder(g, "smaller", &self.declaration.result);
                let p = self.property(v.clone(), &ids(g), fuel)?;
                assume(
                    g,
                    if self.prove_domains || guard.is_true() {
                        p
                    } else {
                        imp(guard, p)
                    },
                    "well-founded induction hypothesis for this smaller call",
                );
                saved.insert(t.clone(), v.clone());
                *t = v;
            }
            Term::Infix(Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Mod, a, b)
            | Term::StructUpdate(a, _, b) => {
                self.smaller(a, g, saved, leaves, fuel, d + 1)?;
                self.smaller(b, g, saved, leaves, fuel, d + 1)?;
            }
            Term::Proj(a, _) | Term::Neg(a) => self.smaller(a, g, saved, leaves, fuel, d + 1)?,
            Term::ListLit(_, xs) => {
                for x in xs {
                    self.smaller(x, g, saved, leaves, fuel, d + 1)?;
                }
            }
            Term::StructLit(_, xs) => {
                for (_, x) in xs {
                    self.smaller(x, g, saved, leaves, fuel, d + 1)?;
                }
            }
            _ => {}
        }
        Ok(())
    }

    fn steps(
        &self,
        t: &Term,
        mut g: Goal,
        mut env: BTreeMap<Bid, Term>,
        mut saved: HashMap<Term, Term>,
        leaves: &mut Vec<Goal>,
        fuel: &mut Fuel,
        d: usize,
    ) -> R<()> {
        fuel.visit(d)?;
        if d > 48 || leaves.len() >= MAX_LEAVES || g.hyps.len() > 128 || g.binders.len() > 128 {
            return Err(LIMIT.into());
        }
        match t {
            Term::Let(b, sort, rhs, body) => {
                let mut v = copy(rhs, &env, &ids(&g), fuel)?;
                self.smaller(&mut v, &mut g, &mut saved, leaves, fuel, 0)?;
                let x = add_binder(&mut g, b.spelling(), sort);
                assume(
                    &mut g,
                    relation(sort, x.clone(), v),
                    "canonical recursive let",
                );
                if env.insert(b.id, x).is_some() {
                    return Err("duplicate induction local".into());
                }
                self.steps(body, g, env, saved, leaves, fuel, d + 1)
            }
            Term::Dite(_, c, a, b)
            | Term::CDite(_, _, c, a, b)
            | Term::Ite(c, a, b)
            | Term::CIte(_, c, a, b) => {
                // Conditional proof binders are deliberately unmapped. A
                // use in a branch makes substitution fail closed.
                let guard = copy(c, &env, &ids(&g), fuel)?;
                let mut yes = g.clone();
                assume(&mut yes, guard.clone(), "true recursive branch");
                self.steps(a, yes, env.clone(), saved.clone(), leaves, fuel, d + 1)?;
                assume(&mut g, not(guard), "false recursive branch");
                self.steps(b, g, env, saved, leaves, fuel, d + 1)
            }
            _ => {
                let mut v = copy(t, &env, &ids(&g), fuel)?;
                self.smaller(&mut v, &mut g, &mut saved, leaves, fuel, 0)?;
                // Keep the exact sequence underneath its len/get operations.
                // Large expressions can still be presented by a typed alias.
                if self.prove_domains {
                    let scope = ids(&g);
                    let mut left = MAX_TERM;
                    if small(&v, &scope, &mut left) {
                        g.claim = self.property(v, &scope, fuel)?;
                        leaves.push(g);
                        return Ok(());
                    }
                }
                let result = add_binder(&mut g, "result", &self.declaration.result);
                assume(
                    &mut g,
                    relation(&self.declaration.result, result.clone(), v),
                    "canonical recursive result",
                );
                g.claim = self.property(result, &ids(&g), fuel)?;
                leaves.push(g);
                Ok(())
            }
        }
    }
}
#[path = "prerequisites.rs"]
mod prerequisites;

impl DefinitionBodies {
    // A call-site result predicate can observe a nonrecursive record wrapper
    // whose body contains an admitted recursive call. Expand just that wrapper
    // into the exact result predicate first. Domain checks and the recursive
    // supplier's refinements are subsequently proved at these actual arguments.
    fn wrapped_result(&self, g: &Goal) -> Option<Goal> {
        let mut fuel = Fuel(32_768);
        fn name_of(t: &Term) -> Option<(&str, &str)> {
            let Term::App(f, _) = t else { return None };
            let Term::SpecFn { module, name } = f.as_ref() else {
                return None;
            };
            Some((module, name))
        }
        let wrapper = |t: &Term| {
            let Some((m, n)) = name_of(t) else {
                return false;
            };
            self.induction
                .0
                .get(&(m.into(), n.into()))
                .is_some_and(|p| !p.recursive)
        };
        let target = inspect(&g.claim, &mut fuel, 0, &wrapper).ok()??;
        let (module, name) = name_of(target)?;
        let p = self.induction.0.get(&(module.into(), name.into()))?;
        let outer = ids(g);
        let instantiate = |result, fuel: &mut Fuel| {
            copy(&p.full, &BTreeMap::from([(p.id, result)]), &outer, fuel)
        };
        let expected = instantiate(target.clone(), &mut fuel).ok()?;
        if !super::same_formula(&g.claim, &expected) {
            return None;
        }
        let body = self.observed_body(target, &outer)?;
        let recursive =
            |t: &Term| name_of(t).is_some_and(|(m, n)| self.recursive_body(m, n).is_some());
        if inspect(&body, &mut fuel, 0, &recursive).ok()?.is_none() {
            return None;
        }
        let mut out = g.clone();
        out.claim = instantiate(body, &mut fuel).ok()?;
        Some(out)
    }

    /// Prove every returned goal, including every caller case, to use this
    /// well-founded induction. None of the function's return properties or
    /// other declarations' result claims are assumed as a theorem.
    pub fn recursive_induction_goals(&self, goal: &Goal) -> R<Vec<Goal>> {
        let wrapper = self.wrapped_result(goal);
        let (mut pass, mut caller) = Context::observe(self, wrapper.as_ref().unwrap_or(goal))?;
        // Canonical result WF embeds the whole return expression, including
        // its scoped lets, beneath len/get. Eliminate those aliases only by
        // capture-free substitution; retain the original if a copy is too big.
        if inspect(&caller.claim, &mut pass.fuel, 0, &|t| {
            matches!(t, Term::Let(..))
        })?
        .is_some()
        {
            let env = pass.outer.iter().map(|id| (*id, Term::Var(*id))).collect();
            let mut local = Fuel(pass.fuel.0.min(16_384));
            let available = local.0;
            let expanded = copy(&caller.claim, &env, &pass.outer, &mut local);
            pass.fuel.0 -= available - local.0;
            if let Ok(t) = expanded {
                caller.claim = t;
            }
        }
        let observed = std::mem::take(&mut pass.observed);
        let pointwise = inspect(&caller.claim, &mut pass.fuel, 0, &|t| {
            matches!(t, Term::Forall(..))
                || matches!(t,Term::App(f,_) if **f==Term::Const("Makoto.Seq.get"))
        })?
        .is_some();
        let mut keys = vec![];
        if pointwise {
            let mut suppliers = vec![];
            prerequisites::arrays(&caller.claim, &mut suppliers, &mut pass.fuel, 0)?;
            // The domain of an observed recursive call can itself ask for
            // the result wellformedness of a nonrecursive argument.
            for (call, _) in &observed {
                if let Term::App(_, args) = call {
                    for arg in args {
                        if let Term::App(f, _) = arg {
                            if let Term::SpecFn { module, name } = f.as_ref() {
                                let key = (module.clone(), name.clone());
                                if !suppliers.contains(&key) {
                                    suppliers.push(key);
                                }
                            }
                        }
                    }
                }
            }
            for key in suppliers {
                if let Some((name, prop)) = self.induction.0.get_key_value(&key) {
                    if !prop.recursive {
                        prerequisites::order(self, name, &mut keys, &mut vec![], &mut pass.fuel)?;
                    }
                }
            }
        }
        for (call, _) in &observed {
            let Term::App(f, _) = call else {
                continue;
            };
            let Term::SpecFn { module, name } = &**f else {
                continue;
            };
            let Some((key, _)) = self
                .induction
                .0
                .get_key_value(&(module.clone(), name.clone()))
            else {
                continue;
            };
            if pointwise {
                prerequisites::order(self, key, &mut keys, &mut vec![], &mut pass.fuel)?;
            } else {
                keys.push(key);
                break;
            }
        }
        if keys.is_empty() {
            return Err("no eligible recursive result property".into());
        }
        let mut schemas: Vec<Schema<'_>> = vec![];
        let mut leaves = vec![];
        for key in keys {
            let prop = &self.induction.0[key];
            let declaration = self
                .declaration_body(&key.0, &key.1)
                .ok_or("missing declaration")?;
            let (dom, body) = if prop.recursive {
                if self.recursive_body(&key.0, &key.1).is_none() {
                    return Err("unadmitted induction declaration".into());
                }
                match &declaration.term {
                    Term::Dite(_, d, b, _) | Term::CDite(_, _, d, b, _) => (d.as_ref(), b.as_ref()),
                    _ => return Err("missing canonical recursion domain".into()),
                }
            } else {
                (&Term::True, &declaration.term)
            };
            let property = if pointwise { &prop.full } else { &prop.simple };
            let schema = Schema {
                module: &key.0,
                name: &key.1,
                declaration,
                recursive: prop.recursive,
                dom,
                property_binder: prop.id,
                prop: property,
                prove_domains: !property.structurally_decidable(),
            };
            for mut subgoal in schema.prove(body, &mut pass.fuel)? {
                for prior in &schemas {
                    subgoal = prior.earlier(self, &subgoal, &mut leaves, &mut pass.fuel)?;
                }
                if leaves.len() >= 60 {
                    return Err(LIMIT.into());
                }
                leaves.push(subgoal);
            }
            // Only after all its path obligations have been queued may the
            // theorem enter the environment for subsequently generated steps.
            schemas.push(schema);
        }
        caller.binders.extend(std::mem::take(&mut pass.fresh));
        // An integer-indexed universal can refer to a data conditional such
        // as get(if n=0 then base else self(n-1),i). Split only on a small
        // condition closed over this caller's outer binders. Both complete
        // branches are returned even when one appears impossible.
        let mut callers = vec![caller];
        let candidate = inspect(&callers[0].claim, &mut pass.fuel, 0, &|t| {
            let Some(c) = condition(t) else {
                return false;
            };
            let mut remaining = MAX_TERM;
            small(c, &pass.outer, &mut remaining)
        })?;
        let guard = candidate.and_then(condition).cloned();
        if let Some(c) = guard {
            let original = callers.pop().expect("one caller");
            for truth in [true, false] {
                let mut branch = original.clone();
                specialize(&mut branch.claim, &c, truth, &mut pass.fuel, 0)?;
                assume(
                    &mut branch,
                    if truth { c.clone() } else { not(c.clone()) },
                    "recursive caller conditional",
                );
                callers.push(branch);
            }
        }
        for mut caller in callers {
            for schema in &schemas {
                let mut domains = vec![];
                schema.apply(&mut pass, &mut caller, &observed, &mut domains)?;
                for mut domain in domains {
                    // These prerequisite theorems have already been queued
                    // in full. The domain itself still needs a proof.
                    for prior in schemas.iter().filter(|s| !s.recursive) {
                        domain = prior.earlier(self, &domain, &mut leaves, &mut pass.fuel)?;
                    }
                    if leaves.len() >= 60 {
                        return Err(LIMIT.into());
                    }
                    leaves.push(domain);
                }
                // The initial observations contained recursive calls only.
                if self.recursive_body(schema.module, schema.name).is_none() {
                    caller = schema.earlier(self, &caller, &mut leaves, &mut pass.fuel)?;
                }
            }
            leaves.push(caller);
        }
        Ok(leaves)
    }
}
