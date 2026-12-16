//! One layer of equations for observed, structurally admitted recursive calls.
//! Each fresh value can be interpreted by the original application. Instantiating
//! the canonical declaration retains its actual domain guard and both defaults.
//! Calls appearing only in the instantiated RHS are never themselves unfolded.
use crate::ground::Body;
use crate::term::{conj, disj, eq, imp, infix, not, Bid, Bv, Carrier, Op, Term};
use crate::{DefinitionBodies, Goal, GoalBinder, Hyp};
use std::collections::{BTreeMap, BTreeSet, HashMap};

const LIMIT: &str = "native proof limit: one-layer recursive equations";
const MAX_OBSERVATIONS: usize = 32;
const MAX_TERM: usize = 128;
const MAX_VISITS: usize = 65_536;
const MAX_FACTS: usize = 128;
type R<T> = Result<T, String>;

struct Fuel(usize);
impl Fuel {
    fn visit(&mut self, d: usize) -> R<()> {
        if d > 128 || self.0 == 0 {
            return Err(LIMIT.into());
        }
        self.0 -= 1;
        Ok(())
    }
}

// Registered calls have only small, binder-free, well-scoped actuals. The
// traversal never moves a call through a binder, or copies an elaboration hole.
fn small(t: &Term, outer: &BTreeSet<Bid>, left: &mut usize) -> bool {
    small_in(t, &|id| outer.contains(id), left)
}

pub(crate) fn small_in(t: &Term, allowed: &impl Fn(&Bid) -> bool, left: &mut usize) -> bool {
    if *left == 0 {
        return false;
    }
    *left -= 1;
    match t {
        Term::Var(id) => allowed(id),
        Term::Int(_)
        | Term::Nat(_)
        | Term::Const(_)
        | Term::True
        | Term::False
        | Term::BTrue
        | Term::BFalse
        | Term::Unit
        | Term::Ctor { .. }
        | Term::SpecFn { .. }
        | Term::NoneLit(_) => true,
        Term::Not(a) | Term::BNot(a) | Term::Neg(a) | Term::Proj(a, _) => {
            small_in(a, allowed, left)
        }
        Term::Infix(_, a, b) | Term::StructUpdate(a, _, b) => {
            small_in(a, allowed, left) && small_in(b, allowed, left)
        }
        Term::App(f, xs) => {
            small_in(f, allowed, left) && xs.iter().all(|x| small_in(x, allowed, left))
        }
        Term::ListLit(_, xs) => xs.iter().all(|x| small_in(x, allowed, left)),
        Term::Ite(c, a, b) | Term::CIte(_, c, a, b) => {
            small_in(c, allowed, left) && small_in(a, allowed, left) && small_in(b, allowed, left)
        }
        Term::StructLit(_, fields) => fields.iter().all(|(_, v)| small_in(v, allowed, left)),
        _ => false,
    }
}

// Equality up to the bound identities of a regenerated universal, used only
// for recognizing an already available premise such as a list element guard.
fn same(a: &Term, b: &Term, scope: &mut Vec<(Bid, Bid)>, left: &mut usize) -> bool {
    if *left == 0 {
        return false;
    }
    *left -= 1;
    match (a, b) {
        (Term::Var(x), Term::Var(y)) => {
            let bound_x = scope.iter().rev().find(|(u, _)| u == x);
            let bound_y = scope.iter().rev().find(|(_, v)| v == y);
            match (bound_x, bound_y) {
                (None, None) => x == y,
                (Some(u), Some(v)) => u == v,
                _ => false,
            }
        }
        (Term::Forall(x, c, p), Term::Forall(y, k, q)) if c == k => {
            scope.push((x.id, y.id));
            let yes = same(p, q, scope, left);
            scope.pop();
            yes
        }
        (Term::Infix(op, a, b), Term::Infix(o, x, y)) => {
            op == o && same(a, x, scope, left) && same(b, y, scope, left)
        }
        (Term::App(f, args), Term::App(g, xs)) => {
            args.len() == xs.len()
                && same(f, g, scope, left)
                && args.iter().zip(xs).all(|(u, v)| same(u, v, scope, left))
        }
        (Term::StructLit(c, fs), Term::StructLit(d, gs)) => {
            c == d
                && fs.len() == gs.len()
                && fs
                    .iter()
                    .zip(gs)
                    .all(|((f, a), (g, b))| f == g && same(a, b, scope, left))
        }
        (Term::ListLit(c, xs), Term::ListLit(d, ys)) => {
            c == d
                && xs.len() == ys.len()
                && xs.iter().zip(ys).all(|(a, b)| same(a, b, scope, left))
        }
        (Term::Ite(c, a, b), Term::Ite(k, u, v)) => {
            same(c, k, scope, left) && same(a, u, scope, left) && same(b, v, scope, left)
        }
        (Term::Proj(a, f), Term::Proj(b, g)) => f == g && same(a, b, scope, left),
        (Term::Not(a), Term::Not(b)) | (Term::Neg(a), Term::Neg(b)) => same(a, b, scope, left),
        (Term::Int(x), Term::Int(y)) | (Term::Nat(x), Term::Nat(y)) => x == y,
        (Term::Const(x), Term::Const(y)) => x == y,
        (Term::SpecFn { module: a, name: n }, Term::SpecFn { module: b, name: m }) => {
            a == b && n == m
        }
        (Term::True, Term::True)
        | (Term::False, Term::False)
        | (Term::BTrue, Term::BTrue)
        | (Term::BFalse, Term::BFalse) => true,
        _ => false,
    }
}

fn cancel_mod(t: &mut Term) {
    let Term::Infix(op, inner, delta) = t else {
        return;
    };
    // Reduction modulo a fixed positive integer preserves +, - and *.
    // Remove an immediately redundant reduction without changing the
    // representative of the enclosing Euclidean remainder.
    if *op == Op::Mod && matches!(delta.as_ref(),Term::Int(d) if *d>0.into()) {
        if let Term::Infix(Op::Add | Op::Sub | Op::Mul, a, b) = inner.as_mut() {
            for part in [a, b] {
                if let Term::Infix(Op::Mod, src, d) = part.as_mut() {
                    if d == delta {
                        *part = std::mem::replace(src, Box::new(Term::Unit));
                    }
                }
            }
        }
    }
}

// Both annotations are explicit Int literals. These inverse shifts therefore
// operate in mathematical integers; truncated natural subtraction is excluded.
fn cancel_shift(t: &mut Term) {
    let Term::Infix(op, inner, delta) = t else {
        return;
    };
    if let (Op::Sub, Term::Int(c), Term::Infix(Op::Add, x, k)) =
        (*op, inner.as_ref(), delta.as_mut())
    {
        if let Term::Int(k) = k.as_ref() {
            *t = infix(
                Op::Sub,
                Term::Int(c - k),
                *std::mem::replace(x, Box::new(Term::Unit)),
            );
            return;
        }
    }
    let Term::Int(k) = &**delta else {
        return;
    };
    let Term::Infix(other, value, prev) = &mut **inner else {
        return;
    };
    // Shift a literal endpoint into the subject of an integer comparison.
    // This makes the source's (used+1 = 64) and the definition's
    // (used = 63) literally the same guard for congruence.
    if matches!(*op, Op::Eq | Op::Ne)
        && matches!(*other, Op::Add | Op::Sub)
        && matches!(prev.as_ref(), Term::Int(_))
    {
        let Term::Int(n) = prev.as_ref() else {
            unreachable!()
        };
        let limit = if *other == Op::Add { k - n } else { k + n };
        *t = infix(
            *op,
            *std::mem::replace(value, Box::new(Term::Unit)),
            Term::Int(limit),
        );
        return;
    }
    if matches!((*op, *other), (Op::Add, Op::Sub) | (Op::Sub, Op::Add))
        && matches!(&**prev,Term::Int(n) if n==k)
    {
        *t = *std::mem::replace(value, Box::new(Term::Unit));
    } else if *other == Op::Add {
        // (x + (y ± k)) ∓ k = x + y, with k explicitly an Int.
        if let Term::Infix(inner_op, y, n) = &mut **prev {
            if matches!((*op, *inner_op), (Op::Add, Op::Sub) | (Op::Sub, Op::Add))
                && matches!(n.as_ref(), Term::Int(n) if n==k)
            {
                *t = infix(
                    Op::Add,
                    *std::mem::replace(value, Box::new(Term::Unit)),
                    *std::mem::replace(y, Box::new(Term::Unit)),
                );
            }
        }
    }
}

fn learn(known: &mut Vec<Term>, fuel: &mut Fuel, t: &Term, d: usize) -> R<()> {
    fuel.visit(d)?;
    if let Term::Infix(Op::And, a, b) = t {
        learn(known, fuel, a, d + 1)?;
        learn(known, fuel, b, d + 1)?;
    } else if known.len() < 128 {
        // A successful self-comparison also bounds the size of the copy.
        let mut left = MAX_TERM;
        if same(t, t, &mut vec![], &mut left) {
            known.push(t.clone());
            if known.len() > 126 {
                return Ok(());
            }
            if let Term::Infix(Op::Eq, wrapper, v) = t {
                if let Term::App(f, xs) = wrapper.as_ref() {
                    if matches!(f.as_ref(), Term::Const("decide" | "Makoto.toBool")) {
                        if let ([p], Term::BTrue | Term::BFalse) = (xs.as_slice(), v.as_ref()) {
                            let yes = v.as_ref() == &Term::BTrue;
                            known.push(if yes { p.clone() } else { not(p.clone()) });
                            if let Term::Infix(op, a, b) = p {
                                let opposite = match op {
                                    Op::Lt => Some(Op::Ge),
                                    Op::Le => Some(Op::Gt),
                                    Op::Ge => Some(Op::Lt),
                                    Op::Gt => Some(Op::Le),
                                    _ => None,
                                };
                                if let Some(dual) = opposite {
                                    let other = infix(dual, *a.clone(), *b.clone());
                                    known.push(if yes { not(other) } else { other });
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

fn simplify_guard(known: &[Term], fuel: &mut Fuel, t: Term, d: usize) -> R<Term> {
    fuel.visit(d)?;
    for p in known {
        let mut left = MAX_TERM;
        if same(&t, p, &mut vec![], &mut left) {
            return Ok(Term::True);
        }
        if let Term::Not(q) = p {
            let mut left = MAX_TERM;
            if same(&t, q, &mut vec![], &mut left) {
                return Ok(Term::False);
            }
        }
    }
    Ok(match t {
        Term::Infix(op @ (Op::Eq | Op::Ne | Op::Lt | Op::Le | Op::Gt | Op::Ge), a, b)
            if matches!((a.as_ref(), b.as_ref()), (Term::Int(_), Term::Int(_))) =>
        {
            let (Term::Int(x), Term::Int(y)) = (a.as_ref(), b.as_ref()) else {
                unreachable!()
            };
            let yes = match op {
                Op::Eq => x == y,
                Op::Ne => x != y,
                Op::Lt => x < y,
                Op::Le => x <= y,
                Op::Gt => x > y,
                Op::Ge => x >= y,
                _ => unreachable!(),
            };
            if yes {
                Term::True
            } else {
                Term::False
            }
        }
        Term::Infix(Op::And, a, b) => {
            let a = simplify_guard(known, fuel, *a, d + 1)?;
            let b = simplify_guard(known, fuel, *b, d + 1)?;
            if a == Term::False || b == Term::False {
                Term::False
            } else {
                conj(vec![a, b])
            }
        }
        Term::Not(a) => match simplify_guard(known, fuel, *a, d + 1)? {
            Term::True => Term::False,
            Term::False => Term::True,
            a => not(a),
        },
        t => t,
    })
}

struct Context<'a> {
    defs: &'a DefinitionBodies,
    selected: Option<(String, String)>,
    include_recursive: bool,
    reduce_mods: bool,
    outer: BTreeSet<Bid>,
    integers: BTreeSet<Bid>,
    values: HashMap<Term, Term>,
    observed: Vec<(Term, Term)>,
    registry: Vec<(Term, Term)>,
    congruent_branches: Vec<Term>,
    reconstructed_branches: Vec<Term>,
    fresh: Vec<GoalBinder>,
    facts: Vec<Hyp>,
    known: Vec<Term>,
    fuel: Fuel,
}

impl<'a> Context<'a> {
    // If a large return expression exceeds the substitution bound, retain
    // any individually checkable sibling branches. Never detach a branch
    // from its original conditions or transport a proof witness out of scope.
    fn partial(
        &mut self,
        t: &Term,
        env: &BTreeMap<Bid, Term>,
        blocked: &mut BTreeSet<Bid>,
        path: &mut Vec<Term>,
        value: &Term,
        sort: &Carrier,
        claim: &Term,
        sufficient: &mut Vec<Term>,
        depth: usize,
    ) -> R<()> {
        self.fuel.visit(depth)?;
        if path.len() >= 8 {
            return Ok(());
        }
        let mut copy = |t: &Term| {
            Substitute {
                locals: BTreeSet::new(),
                fuel: &mut self.fuel,
                env: env.clone(),
                forbidden: blocked.clone(),
                outer: &self.outer,
            }
            .copy(t, 0)
        };
        if let Term::Let(b, carrier, rhs, body) = t {
            if self.fresh.len() >= 128 || self.facts.len() >= MAX_FACTS || env.contains_key(&b.id) {
                return Ok(());
            }
            let Ok(mut rhs) = copy(rhs) else {
                return Ok(());
            };
            self.rewrite(&mut rhs, false, 0)?;
            let alias = Bv::new("recLet");
            self.outer.insert(alias.id);
            self.fresh.push(GoalBinder {
                bv: alias.clone(),
                carrier: carrier.clone(),
                source: "recursive let value".into(),
            });
            let op = if carrier == &Carrier::Prop {
                Op::Iff
            } else {
                Op::Eq
            };
            // A fresh alias is interpreted by precisely this total RHS. Its
            // equality cannot constrain any previously introduced value.
            self.facts.push(Hyp {
                term: infix(op, alias.var(), rhs),
                origin: "recursive let equation".into(),
            });
            let mut locals = env.clone();
            locals.insert(b.id, alias.var());
            return self.partial(
                body,
                &locals,
                blocked,
                path,
                value,
                sort,
                claim,
                sufficient,
                depth + 1,
            );
        }
        let (w, c, a, b) = match t {
            Term::Dite(w, c, a, b) | Term::CDite(_, w, c, a, b) => (Some(w.id), c, a, b),
            Term::Ite(c, a, b) | Term::CIte(_, c, a, b) => (None, c, a, b),
            _ => {
                if let Ok(mut rhs) = copy(t) {
                    self.rewrite(&mut rhs, false, 0)?;
                    self.branches(value, sort, rhs, path, claim, sufficient, 0)?;
                }
                return Ok(());
            }
        };
        let Ok(mut c) = copy(c) else { return Ok(()) };
        self.rewrite(&mut c, false, 0)?;
        let guard = simplify_guard(&self.known, &mut self.fuel, c, 0)?;
        if let Some(id) = w {
            if env.contains_key(&id) || !blocked.insert(id) {
                return Err(LIMIT.into());
            }
        }
        for (condition, body) in [(guard.clone(), a), (not(guard), b)] {
            let condition = simplify_guard(&self.known, &mut self.fuel, condition, 0)?;
            if condition == Term::False {
                continue;
            }
            let added = !condition.is_true();
            if added {
                path.push(condition);
            }
            self.partial(
                body,
                env,
                blocked,
                path,
                value,
                sort,
                claim,
                sufficient,
                depth + 1,
            )?;
            if added {
                path.pop();
            }
        }
        if let Some(id) = w {
            blocked.remove(&id);
        }
        Ok(())
    }
    fn observe(defs: &'a DefinitionBodies, goal: &Goal) -> R<(Self, Goal)> {
        Self::select(defs, goal, None)
    }
    fn select(
        defs: &'a DefinitionBodies,
        goal: &Goal,
        selected: Option<(String, String)>,
    ) -> R<(Self, Goal)> {
        Self::selection(defs, goal, selected, false, false)
    }
    fn selection(
        defs: &'a DefinitionBodies,
        goal: &Goal,
        selected: Option<(String, String)>,
        include_recursive: bool,
        reduce_mods: bool,
    ) -> R<(Self, Goal)> {
        if goal.binders.len() > 4096 || goal.hyps.len() > 256 {
            return Err(LIMIT.into());
        }
        let mut pass = Context {
            defs,
            selected,
            include_recursive,
            reduce_mods,
            outer: goal.binders.iter().map(|b| b.bv.id).collect(),
            integers: goal
                .binders
                .iter()
                .filter(|b| b.carrier == Carrier::Int)
                .map(|b| b.bv.id)
                .collect(),
            values: HashMap::new(),
            observed: vec![],
            registry: vec![],
            congruent_branches: vec![],
            reconstructed_branches: vec![],
            fresh: vec![],
            facts: vec![],
            known: vec![],
            fuel: Fuel(MAX_VISITS),
        };
        let mut out = goal.clone();
        pass.rewrite(&mut out.claim, true, 0)?;
        for h in &mut out.hyps {
            pass.rewrite(&mut h.term, true, 0)?;
            learn(&mut pass.known, &mut pass.fuel, &h.term, 0)?;
        }
        Ok((pass, out))
    }

    fn rewrite(&mut self, t: &mut Term, original: bool, d: usize) -> R<()> {
        self.fuel.visit(d)?;
        let child = d + 1;
        match t {
            Term::App(f, args) => {
                for a in args.iter_mut() {
                    self.rewrite(a, original, child)?;
                }
                let Term::SpecFn { module, name } = &**f else {
                    return Ok(());
                };
                let declared = match &self.selected {
                    None => self.defs.recursive_body(module, name),
                    Some((m, n)) if module == m && name == n => {
                        self.defs.declaration_body(module, name)
                    }
                    Some(_) if self.include_recursive => self.defs.recursive_body(module, name),
                    Some(_) => None,
                };
                let Some(body) = declared else {
                    return Ok(());
                };
                if body.params.len() != args.len() {
                    return Err("wrong arity for recursive equation".into());
                }
                if let Some(v) = self.values.get(t) {
                    *t = v.clone();
                    return Ok(());
                }
                let mut left = MAX_TERM;
                if self.values.len() >= MAX_OBSERVATIONS || !small(t, &self.outer, &mut left) {
                    return Ok(());
                }
                let bv = Bv::new("rec");
                let var = bv.var();
                self.outer.insert(bv.id);
                self.fresh.push(GoalBinder {
                    bv,
                    carrier: body.result.clone(),
                    source: "recursive application".into(),
                });
                self.values.insert(t.clone(), var.clone());
                self.registry.push((t.clone(), var.clone()));
                if original {
                    self.observed.push((t.clone(), var.clone()));
                }
                *t = var;
            }
            Term::ListLit(_, xs) => {
                for x in xs {
                    self.rewrite(x, original, child)?;
                }
            }
            Term::StructLit(_, fields) => {
                for (_, v) in fields {
                    self.rewrite(v, original, child)?;
                }
            }
            Term::Let(_, _, a, b) | Term::Infix(_, a, b) | Term::StructUpdate(a, _, b) => {
                self.rewrite(a, original, child)?;
                self.rewrite(b, original, child)?;
                cancel_shift(t);
                if self.reduce_mods {
                    cancel_mod(t);
                }
                if let Term::Infix(Op::Add, left, right) = t {
                    if let (Term::Var(x), Term::Infix(Op::Sub, a, b)) =
                        (left.as_ref(), right.as_ref())
                    {
                        if matches!(a.as_ref(),Term::Var(y) if self.integers.contains(y))
                            && self.integers.contains(x)
                            && b == left
                        {
                            *t = a.as_ref().clone();
                        }
                    }
                }
            }
            // Registered applications may mention only outer goal binders.
            // Looking below a quantifier therefore observes only closed-over
            // occurrences, never an application of its local variable.
            Term::Forall(_, _, a)
            | Term::Exists(_, _, a)
            | Term::Not(a)
            | Term::Neg(a)
            | Term::BNot(a)
            | Term::Proj(a, _) => self.rewrite(a, original, child)?,
            Term::Dite(_, c, a, b)
            | Term::CDite(_, _, c, a, b)
            | Term::Ite(c, a, b)
            | Term::CIte(_, c, a, b) => {
                self.rewrite(c, original, child)?;
                self.rewrite(a, original, child)?;
                self.rewrite(b, original, child)?;
            }
            _ => {}
        }
        Ok(())
    }

    // Use only explicit positive equalities and first-order congruence.
    // This removes large word-construction identities already present in SSA
    // without asking the arithmetic checker to interpret their bit operations.
    fn equal(&mut self, a: &Term, b: &Term, d: usize) -> R<bool> {
        self.fuel.visit(d)?;
        if a == b {
            return Ok(true);
        }
        if d >= 32 {
            return Ok(false);
        }
        if self.known.iter().any(|p|matches!(p,Term::Infix(Op::Eq,x,y) if (x.as_ref()==a&&y.as_ref()==b)||(x.as_ref()==b&&y.as_ref()==a))) {return Ok(true);}
        match (a, b) {
            (Term::App(f, xs), Term::App(g, ys)) if f == g && xs.len() == ys.len() => {
                for (x, y) in xs.iter().zip(ys) {
                    if !self.equal(x, y, d + 1)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            (Term::Infix(op, x, y), Term::Infix(other, u, v)) if op == other => {
                Ok(self.equal(x, u, d + 1)? && self.equal(y, v, d + 1)?)
            }
            (Term::Proj(x, f), Term::Proj(y, g)) if f == g => self.equal(x, y, d + 1),
            _ => Ok(false),
        }
    }

    fn congruences(&mut self) -> R<()> {
        for h in &self.known {
            let Term::Infix(Op::Le, a, b) = h else {
                continue;
            };
            if ![a, b].into_iter().all(|t| {
                matches!(t.as_ref(), Term::Int(_))
                    || matches!(t.as_ref(),Term::Var(v) if self.integers.contains(v))
            }) {
                continue;
            }
            let closed = self.known.iter().any(|k| {
                let strict = match k {
                    Term::Not(p) => p.as_ref(),
                    Term::Infix(Op::Eq, l, r) if r.as_ref() == &Term::BFalse => {
                        let Term::App(f, x) = l.as_ref() else {
                            return false;
                        };
                        let [p] = x.as_slice() else {
                            return false;
                        };
                        if !matches!(f.as_ref(), Term::Const("decide" | "Makoto.toBool")) {
                            return false;
                        }
                        p
                    }
                    _ => return false,
                };
                matches!(strict,Term::Infix(Op::Lt,l,r) if l==a&&r==b)
            });
            if closed && self.facts.len() < MAX_FACTS {
                self.facts.push(Hyp {
                    term: eq(*a.clone(), *b.clone()),
                    origin: "closed integer loop endpoint".into(),
                });
            }
        }
        for (i, (call, v)) in self.registry.iter().enumerate() {
            let Term::App(f, args) = call else {
                unreachable!()
            };
            let Term::SpecFn { module, name } = &**f else {
                unreachable!()
            };
            let body = self
                .defs
                .declaration_body(module, name)
                .ok_or("missing congruence signature")?;
            for (other, w) in &self.registry[..i] {
                self.fuel.visit(0)?;
                if self.facts.len() >= MAX_FACTS {
                    return Ok(());
                }
                let Term::App(g, xs) = other else {
                    continue;
                };
                if f != g {
                    continue;
                }
                let mut needed = vec![];
                let mut compatible = true;
                for ((a, b), (_, sort)) in args.iter().zip(xs).zip(&body.params) {
                    if a != b {
                        if needed.len() >= 2 {
                            compatible = false;
                            break;
                        }
                        needed.push(infix(
                            if *sort == Carrier::Prop {
                                Op::Iff
                            } else {
                                Op::Eq
                            },
                            a.clone(),
                            b.clone(),
                        ));
                    }
                }
                if compatible {
                    let op = if body.result == Carrier::Prop {
                        Op::Iff
                    } else {
                        Op::Eq
                    };
                    self.facts.push(Hyp {
                        term: imp(conj(needed), infix(op, v.clone(), w.clone())),
                        origin: "congruence of observed recursive applications".into(),
                    });
                }
            }
        }
        Ok(())
    }

    fn literal_cells(&mut self) {
        for h in &self.known {
            let Term::Infix(Op::Eq, l, r) = h else {
                continue;
            };
            for (list, value) in [(l, r), (r, l)] {
                let Term::ListLit(Carrier::Int, cells) = list.as_ref() else {
                    continue;
                };
                if cells.len() > 32 || !self.registry.iter().any(|(_, v)| v == value.as_ref()) {
                    continue;
                }
                for (i, cell) in cells.iter().enumerate() {
                    if self.facts.len() >= MAX_FACTS {
                        return;
                    }
                    self.facts.push(Hyp {
                        term: eq(
                            crate::term::seq_get(*value.clone(), crate::term::int(i)),
                            cell.clone(),
                        ),
                        origin: "literal cell of an observed recursive result".into(),
                    });
                }
            }
        }
    }

    fn branches(
        &mut self,
        value: &Term,
        sort: &Carrier,
        term: Term,
        path: &mut Vec<Term>,
        claim: &Term,
        sufficient: &mut Vec<Term>,
        d: usize,
    ) -> R<()> {
        self.fuel.visit(d)?;
        if let Term::Ite(c, a, b) | Term::CIte(_, c, a, b) = term {
            let c = simplify_guard(&self.known, &mut self.fuel, *c, 0)?;
            if c == Term::True {
                return self.branches(value, sort, *a, path, claim, sufficient, d + 1);
            }
            if c == Term::False {
                return self.branches(value, sort, *b, path, claim, sufficient, d + 1);
            }
            if path.len() >= 8 {
                return Err(LIMIT.into());
            }
            path.push(c.clone());
            self.branches(value, sort, *a, path, claim, sufficient, d + 1)?;
            path.pop();
            path.push(not(c));
            self.branches(value, sort, *b, path, claim, sufficient, d + 1)?;
            path.pop();
            return Ok(());
        }
        if self.facts.len() >= MAX_FACTS {
            return Err(LIMIT.into());
        }
        let guard = conj(path.clone());
        let relation = if *sort == Carrier::Prop {
            infix(Op::Iff, value.clone(), term.clone())
        } else {
            eq(value.clone(), term.clone())
        };
        if let Term::Infix(Op::Eq | Op::Iff, l, r) = claim {
            if (&**l == value && **r == term) || (&**r == value && **l == term) {
                sufficient.push(guard.clone());
            } else {
                let other = if &**l == value {
                    Some(r.as_ref())
                } else if &**r == value {
                    Some(l.as_ref())
                } else {
                    None
                };
                let mut conditions = vec![guard.clone()];
                let mut projections = vec![];
                let mut remaining = MAX_TERM;
                if let Some(Term::StructLit(c, fields)) = other {
                    if !matches!(term, Term::StructLit(..))
                        && sort == c
                        && small(&term, &self.outer, &mut remaining)
                        && self.defs.datatypes().fields(c).is_some_and(|declared| {
                            fields.len() <= 32
                                && fields.len() == declared.len()
                                && fields
                                    .iter()
                                    .zip(declared)
                                    .all(|((f, _), (name, _))| f == name)
                        })
                    {
                        for (name, _) in fields {
                            projections.push(Term::Proj(Box::new(term.clone()), name.clone()));
                        }
                    }
                }
                if let Some(Term::ListLit(Carrier::Int, fields)) = other {
                    if !matches!(term, Term::ListLit(..))
                        && fields.len() <= 32
                        && small(&term, &self.outer, &mut remaining)
                        && matches!(sort, Carrier::List(c) if c.as_ref()==&Carrier::Int)
                    {
                        // Every in-range cell and the exact length determine the list.
                        conditions.push(eq(
                            crate::term::seq_len(term.clone()),
                            crate::term::int(fields.len()),
                        ));
                        for i in 0..fields.len() {
                            projections
                                .push(crate::term::seq_get(term.clone(), crate::term::int(i)));
                        }
                    }
                }
                let pairs: Vec<(&Term, &Term)> = match (other, &term) {
                    (Some(Term::App(f, xs)), Term::App(g, ys))
                        if f == g && !xs.is_empty() && xs.len() <= 8 && xs.len() == ys.len() =>
                    {
                        xs.iter().zip(ys).collect()
                    }
                    (Some(Term::StructLit(c, fs)), Term::StructLit(k, gs))
                        if c == k
                            && fs.len() == gs.len()
                            && !fs.is_empty()
                            && fs.len() <= 32
                            && fs.iter().zip(gs).all(|((f, _), (g, _))| f == g) =>
                    {
                        fs.iter().zip(gs).map(|((_, a), (_, b))| (a, b)).collect()
                    }
                    (Some(Term::StructLit(_, fs)), _) if !projections.is_empty() => {
                        fs.iter().map(|(_, v)| v).zip(&projections).collect()
                    }
                    (Some(Term::ListLit(Carrier::Int, xs)), Term::ListLit(Carrier::Int, ys))
                        if xs.len() == ys.len() && xs.len() <= 32 =>
                    {
                        xs.iter().zip(ys).collect()
                    }
                    (Some(Term::ListLit(Carrier::Int, xs)), _) if !projections.is_empty() => {
                        xs.iter().zip(&projections).collect()
                    }
                    _ => vec![],
                };
                if !pairs.is_empty() {
                    for (a, b) in pairs {
                        if !self.equal(a, b, 0)? {
                            conditions.push(simplify_guard(
                                &self.known,
                                &mut self.fuel,
                                eq(a.clone(), b.clone()),
                                0,
                            )?);
                        }
                    }
                    if projections.is_empty() {
                        self.congruent_branches.push(conj(conditions));
                    } else {
                        self.reconstructed_branches.push(conj(conditions));
                    }
                }
            }
        }
        let fact = if guard == Term::True {
            relation
        } else {
            imp(guard, relation)
        };
        self.facts.push(Hyp {
            term: fact,
            origin: "guarded recursive definition equation".into(),
        });
        Ok(())
    }
}

// Substitute only scoped, verifier-selected arguments. Freshen each quantifier.
// Eliminate a local let by its value and a dependent conditional by its ordinary
// conditional only when its proof witness has no occurrence in either branch.
struct Substitute<'a> {
    fuel: &'a mut Fuel,
    env: BTreeMap<Bid, Term>,
    locals: BTreeSet<Bid>,
    forbidden: BTreeSet<Bid>,
    outer: &'a BTreeSet<Bid>,
}
impl Substitute<'_> {
    fn copy(&mut self, t: &Term, d: usize) -> R<Term> {
        self.fuel.visit(d)?;
        let next = d + 1;
        let result = match t {
            Term::Var(i) => {
                if self.forbidden.contains(i) {
                    return Err("dependent proof witness in recursive equation".into());
                }
                let v = self
                    .env
                    .get(i)
                    .ok_or("unbound variable in recursive definition")?;
                let mut left = MAX_TERM;
                // Substitution values contain only outer/scoped identifiers and
                // binder-free terms. A forall binder maps to one fresh variable.
                // A local let value may contain a read or arithmetic on
                // an enclosing quantified variable. Its fresh identifier
                // is admissible only while copying that quantifier's body.
                if !small_in(
                    v,
                    &|id| self.outer.contains(id) || self.locals.contains(id),
                    &mut left,
                ) {
                    return Err(LIMIT.into());
                }
                self.fuel.0 = self.fuel.0.checked_sub(MAX_TERM - left).ok_or(LIMIT)?;
                v.clone()
            }
            Term::Let(b, _, v, body) => {
                let rhs = self.copy(v, next)?;
                if self.env.insert(b.id, rhs).is_some() {
                    return Err("colliding recursive equation let".into());
                }
                let out = self.copy(body, next)?;
                self.env.remove(&b.id);
                out
            }
            Term::Forall(b, c, v) | Term::Exists(b, c, v) => {
                let fresh = Bv::new(b.spelling());
                if self.env.insert(b.id, fresh.var()).is_some() {
                    return Err("colliding quantified variable".into());
                }
                self.locals.insert(fresh.id);
                let body = Box::new(self.copy(v, next)?);
                self.locals.remove(&fresh.id);
                self.env.remove(&b.id);
                if matches!(t, Term::Forall(..)) {
                    Term::Forall(fresh, c.clone(), body)
                } else {
                    Term::Exists(fresh, c.clone(), body)
                }
            }
            Term::Dite(b, c, a, v) | Term::CDite(_, b, c, a, v) => {
                let c = Box::new(self.copy(c, next)?);
                if self.env.contains_key(&b.id) || !self.forbidden.insert(b.id) {
                    return Err("colliding conditional witness".into());
                }
                let a = Box::new(self.copy(a, next)?);
                let v = Box::new(self.copy(v, next)?);
                self.forbidden.remove(&b.id);
                Term::Ite(c, a, v)
            }
            Term::Ite(c, a, b) => Term::Ite(
                Box::new(self.copy(c, next)?),
                Box::new(self.copy(a, next)?),
                Box::new(self.copy(b, next)?),
            ),
            Term::CIte(k, c, a, b) => Term::CIte(
                k.clone(),
                Box::new(self.copy(c, next)?),
                Box::new(self.copy(a, next)?),
                Box::new(self.copy(b, next)?),
            ),
            Term::Infix(o, a, b) => infix(*o, self.copy(a, next)?, self.copy(b, next)?),
            Term::Neg(a) => Term::Neg(Box::new(self.copy(a, next)?)),
            Term::Not(a) => not(self.copy(a, next)?),
            Term::BNot(a) => Term::BNot(Box::new(self.copy(a, next)?)),
            Term::App(f, xs) => Term::App(
                Box::new(self.copy(f, next)?),
                xs.iter()
                    .map(|x| self.copy(x, next))
                    .collect::<Result<_, _>>()?,
            ),
            Term::Proj(a, k) => Term::Proj(Box::new(self.copy(a, next)?), k.clone()),
            Term::ListLit(k, xs) => Term::ListLit(
                k.clone(),
                xs.iter()
                    .map(|x| self.copy(x, next))
                    .collect::<Result<_, _>>()?,
            ),
            Term::StructLit(k, fs) => Term::StructLit(
                k.clone(),
                fs.iter()
                    .map(|(k, v)| Ok((k.clone(), self.copy(v, next)?)))
                    .collect::<R<_>>()?,
            ),
            Term::StructUpdate(s, k, v) => Term::StructUpdate(
                Box::new(self.copy(s, next)?),
                k.clone(),
                Box::new(self.copy(v, next)?),
            ),
            Term::Match(subject, arms) => {
                let subject=Box::new(self.copy(subject,next)?);
                let mut copied=Vec::new();
                for (pattern, arm) in arms {
                    if let crate::term::Pat::Some(Some(b))=pattern {
                        let fresh=Bv::new(b.spelling());
                        if self.env.insert(b.id,fresh.var()).is_some() {
                            return Err("colliding option pattern in definition".into());
                        }
                        self.locals.insert(fresh.id);
                        let value=self.copy(arm,next)?;
                        self.locals.remove(&fresh.id);
                        self.env.remove(&b.id);
                        copied.push((crate::term::Pat::Some(Some(fresh)),value));
                    } else {
                        copied.push((pattern.clone(),self.copy(arm,next)?));
                    }
                }
                Term::Match(subject,copied)
            }
            Term::Hole => return Err("unsupported hole in recursive equation".into()),
            Term::Int(_)
            | Term::Nat(_)
            | Term::Const(_)
            | Term::True
            | Term::False
            | Term::BTrue
            | Term::BFalse
            | Term::Unit
            | Term::Ctor { .. }
            | Term::SpecFn { .. }
            | Term::NoneLit(_)
            | Term::Type(_) => t.clone(),
        };
        if self.locals.is_empty() {
            return Ok(result);
        }
        // Under a quantifier the canonical Core comparison chain contains
        // proof-independent conditionals. Represent its proposition with the
        // same truth table as the corresponding bounded implication.
        Ok(match result {
            Term::Ite(c, y, n) | Term::CIte(Carrier::Prop, c, y, n) if *n == Term::True => {
                imp(*c, *y)
            }
            Term::Ite(c, y, n) | Term::CIte(Carrier::Prop, c, y, n) if *n == Term::False => {
                conj(vec![*c, *y])
            }
            other => other,
        })
    }
}

/// Instantiate an admitted declaration at small observed arguments. Used by
/// positive predicate evaluation on arrays with partially known contents.
pub(crate) fn applied_body(body: &Body, args: Vec<Term>, outer: &BTreeSet<Bid>) -> Option<Term> {
    if args.len() != body.params.len() || args.iter().any(|v| !small(v, outer, &mut { MAX_TERM })) {
        return None;
    }
    Substitute {
        locals: BTreeSet::new(),
        env: body.params.iter().map(|(id, _)| *id).zip(args).collect(),
        fuel: &mut Fuel(4096),
        outer,
        forbidden: BTreeSet::new(),
    }
    .copy(&body.term, 0)
    .ok()
}
pub(crate) fn same_formula(a: &Term, b: &Term) -> bool {
    same(a, b, &mut Vec::new(), &mut 1024)
}

#[path = "equations/helpers.rs"]
mod helpers;

#[path = "equations/induction.rs"]
pub(crate) mod induction;

impl DefinitionBodies {
    /// An outer predicate can be proved from its canonical body with every
    /// nested function and every premise kept at the same interpretation.
    pub fn outer_predicate(&self, goal: &Goal) -> Option<Goal> {
        let Term::App(f, args) = &goal.claim else {
            return None;
        };
        let Term::SpecFn { module, name } = f.as_ref() else {
            return None;
        };
        if self.recursive_body(module, name).is_some()
            || goal.binders.len() > 4096
            || goal.hyps.len() > 384
            || args.len() > 32
        {
            return None;
        }
        let body = self.declaration_body(module, name)?;
        if body.result != Carrier::Prop {
            return None;
        }
        let outer = goal.binders.iter().map(|b| b.bv.id).collect();
        if !small(&goal.claim, &outer, &mut 128) {
            return None;
        }
        let claim = applied_body(body, args.clone(), &outer)?;
        let mut out = goal.clone();
        out.claim = claim;
        Some(out)
    }
    /// Expand just one outer nonrecursive call. Retain nested applications
    /// with their original symbols so equality of their arguments suffices.
    pub fn outer_equation(&self, goal: &Goal) -> Option<Goal> {
        let Term::Infix(Op::Eq, l, r) = &goal.claim else {
            return None;
        };
        if goal.binders.len() > 4096 || goal.hyps.len() > 384 {
            return None;
        }
        let scope = goal.binders.iter().map(|b| b.bv.id).collect();
        for (side, other) in [(r, l), (l, r)] {
            let Term::App(f, xs) = side.as_ref() else {
                continue;
            };
            let Term::SpecFn { module, name } = f.as_ref() else {
                continue;
            };
            if self.recursive_body(module, name).is_some() || !small(side, &scope, &mut 128) {
                continue;
            }
            let Some(body) = self.declaration_body(module, name) else {
                continue;
            };
            if xs.len() != body.params.len() {
                continue;
            }
            let env = body
                .params
                .iter()
                .map(|(id, _)| *id)
                .zip(xs.iter().cloned())
                .collect();
            let mut fuel = Fuel(8192);
            let Ok(rhs) = (Substitute {
                locals: BTreeSet::new(),
                fuel: &mut fuel,
                env,
                forbidden: BTreeSet::new(),
                outer: &scope,
            })
            .copy(&body.term, 0) else {
                continue;
            };
            let mut out = goal.clone();
            out.claim = eq(*other.clone(), rhs);
            return Some(out);
        }
        None
    }

    /// The sufficient predicate claim can also occur under its defining
    /// equivalence. Opening the claim must not place its identity in scope
    /// over the quantifier in that earlier equation. Preserve every outer
    /// variable and accept only a structurally alpha-equivalent copy.
    pub fn separate_predicate_claim(&self, goal: &Goal) -> Option<Term> {
        if !goal.hyps.iter().any(|h| {
            matches!(&h.term, Term::Infix(Op::Iff, _, rhs) if **rhs == goal.claim)
        }) {
            return None;
        }
        let outer: BTreeSet<_> = goal.binders.iter().map(|b| b.bv.id).collect();
        if outer.len() != goal.binders.len() {
            return None;
        }
        let copy = Substitute {
            locals: BTreeSet::new(),
            env: outer.iter().map(|&id| (id, Term::Var(id))).collect(),
            fuel: &mut Fuel(4096),
            outer: &outer,
            forbidden: BTreeSet::new(),
        }.copy(&goal.claim, 0).ok()?;
        (copy != goal.claim && same_formula(&goal.claim, &copy)).then_some(copy)
    }

    /// Capture-avoiding instantiation at a same-carrier, scoped variable.
    pub fn instantiate_scoped(
        &self,
        goal: &Goal,
        b: &Bv,
        c: &Carrier,
        body: &Term,
        x: &Bv,
    ) -> R<Term> {
        if !goal
            .binders
            .iter()
            .any(|v| v.bv.id == x.id && v.carrier == *c)
        {
            return Err("specialization variable outside its carrier scope".into());
        }
        let outer: BTreeSet<_> = goal.binders.iter().map(|b| b.bv.id).collect();
        let mut env: BTreeMap<_, _> = outer.iter().map(|id| (*id, Term::Var(*id))).collect();
        if env.insert(b.id, x.var()).is_some() {
            return Err("local binder collides with outer scope".into());
        }
        Substitute {
            locals: BTreeSet::new(),
            env,
            fuel: &mut Fuel(8192),
            outer: &outer,
            forbidden: BTreeSet::new(),
        }
        .copy(body, 0)
    }
    /// Eliminate one entire positive existential, leaving its witness arbitrary.
    pub fn open_existential(&self, goal: &Goal, index: usize) -> R<Goal> {
        let h = goal.hyps.get(index).ok_or("invalid existential premise")?;
        let Term::Exists(b, c, body) = &h.term else {
            return Err("expected a positive existential premise".into());
        };
        let fresh = Bv::new(b.spelling());
        let mut part = goal.clone();
        part.binders.push(GoalBinder {
            bv: fresh.clone(),
            carrier: c.clone(),
            source: "arbitrary existential witness".into(),
        });
        part.hyps[index].term = self.instantiate_scoped(&part, b, c, body, &fresh)?;
        Ok(part)
    }

    // Expand only the observed nonrecursive constructor supplying a return
    // value. Preserve nested function applications for first-order congruence.
    fn constructor_result(&self, goal: &Goal) -> R<Option<Goal>> {
        let Term::Infix(Op::Eq, l, r) = &goal.claim else {
            return Ok(None);
        };
        let scope: BTreeSet<_> = goal.binders.iter().map(|b| b.bv.id).collect();
        for (call, other) in [(r, l), (l, r)] {
            let Term::App(head, args) = call.as_ref() else {
                continue;
            };
            let Term::SpecFn { module, name } = head.as_ref() else {
                continue;
            };
            if self.recursive_body(module, name).is_some() {
                continue;
            }
            let Some(body) = self.declaration_body(module, name) else {
                continue;
            };
            if !matches!(&body.result, Carrier::Named { .. } | Carrier::List(_))
                || args.len() != body.params.len()
                || !small(call, &scope, &mut 128)
                || !small(other, &scope, &mut 64)
            {
                continue;
            }
            let mut fuel = Fuel(8192);
            let env = body
                .params
                .iter()
                .map(|(i, _)| *i)
                .zip(args.iter().cloned())
                .collect();
            let Ok(rhs) = (Substitute {
                locals: BTreeSet::new(),
                fuel: &mut fuel,
                env,
                outer: &scope,
                forbidden: BTreeSet::new(),
            })
            .copy(&body.term, 0) else {
                continue;
            };
            let mut conditions = vec![];
            match rhs {
                Term::ListLit(Carrier::Int, cells)
                    if cells.len() <= 32
                        && matches!(&body.result,Carrier::List(c) if **c==Carrier::Int) =>
                {
                    conditions.push(eq(
                        crate::term::seq_len(*other.clone()),
                        crate::term::int(cells.len()),
                    ));
                    for (i, v) in cells.into_iter().enumerate() {
                        conditions.push(eq(
                            crate::term::seq_get(*other.clone(), crate::term::int(i)),
                            v,
                        ));
                    }
                }
                Term::StructLit(c, fields)
                    if c == body.result
                        && fields.len() <= 32
                        && self.datatypes().fields(&c).is_some_and(|declared| {
                            fields.len() == declared.len()
                                && fields.iter().zip(declared).all(|((f, _), (k, _))| f == k)
                        }) =>
                {
                    for (field, v) in fields {
                        conditions.push(eq(Term::Proj(other.clone(), field), v));
                    }
                }
                _ => continue,
            }
            let mut rewritten = goal.clone();
            rewritten.claim = conj(conditions);
            let (mut pass, mut out) = Context::selection(self, &rewritten, None, false, true)?;
            pass.congruences()?;
            pass.literal_cells();
            out.binders.extend(pass.fresh);
            out.hyps.extend(pass.facts);
            return Ok(Some(out));
        }
        Ok(None)
    }

    /// Add guarded consequences of one layer of admitted recursive definitions.
    pub fn recursive_equations(&self, goal: &Goal) -> R<Goal> {
        self.equations(goal, true)
    }

    /// One canonical equation layer without further scalar helper equations.
    /// Retaining the original claim lets a caller use a non-base recurrence
    /// even when another branch would suffice to prove the same proposition.
    pub fn core_recursive_equations(&self, goal: &Goal) -> R<Goal> {
        self.equations(goal, false)
    }

    fn equations(&self, goal: &Goal, helpers: bool) -> R<Goal> {
        if let Some(result) = self.constructor_result(goal)? {
            return Ok(result);
        }
        // A single named nonrecursive call directly compared by the goal
        // can use its checked body in the same scoped equation procedure.
        // All other function symbols remain opaque in that translation.
        let direct = match &goal.claim {
            Term::Infix(Op::Eq | Op::Iff, l, r) => [r, l].into_iter().find_map(|side| {
                let Term::App(f, _) = side.as_ref() else {
                    return None;
                };
                let Term::SpecFn { module, name } = f.as_ref() else {
                    return None;
                };
                (self.recursive_body(module, name).is_none()
                    && self.declaration_body(module, name).is_some())
                .then(|| (module.clone(), name.clone()))
            }),
            _ => None,
        };
        let (mut pass, mut out) = Context::selection(self, goal, direct, true, false)?;
        if pass.observed.is_empty() {
            return Err("no observed recursive application".into());
        }
        let mut sufficient = vec![];
        let mut predicate = None;
        let mut generated = std::collections::BTreeSet::new();
        for (call, value) in std::mem::take(&mut pass.observed) {
            let Term::App(head, actual) = call else {
                unreachable!()
            };
            let Term::SpecFn { module, name } = *head else {
                unreachable!()
            };
            generated.insert((module.clone(), name.clone()));
            let Body {
                params,
                result,
                term,
            } = self
                .declaration_body(&module, &name)
                .expect("registered admitted body");
            let env: BTreeMap<_, _> = params.iter().map(|(id, _)| *id).zip(actual).collect();
            let mut subst = Substitute {
                locals: BTreeSet::new(),
                fuel: &mut pass.fuel,
                env: env.clone(),
                forbidden: BTreeSet::new(),
                outer: &pass.outer,
            };
            let Ok(mut rhs) = subst.copy(term, 0) else {
                pass.partial(
                    term,
                    &env,
                    &mut BTreeSet::new(),
                    &mut vec![],
                    &value,
                    result,
                    &out.claim,
                    &mut sufficient,
                    0,
                )?;
                continue;
            };
            pass.rewrite(&mut rhs, false, 0)?;
            if pass.selected.as_ref() == Some(&(module.clone(), name.clone()))
                && result == &Carrier::Prop
                && matches!(&out.claim,Term::Infix(Op::Iff,l,r) if l.as_ref()==&Term::True && r.as_ref()==&value)
            {
                predicate = Some(rhs.clone());
            }
            pass.branches(
                &value,
                result,
                rhs,
                &mut vec![],
                &out.claim,
                &mut sufficient,
                0,
            )?;
        }
        // Each collected guard independently implies this exact equality. The
        // arithmetic checker must prove their disjunction from existing facts.
        if let Some(claim) = predicate {
            out.claim = claim;
        } else if !sufficient.is_empty() {
            out.claim = disj(sufficient);
        } else if !pass.congruent_branches.is_empty() {
            out.claim = disj(std::mem::take(&mut pass.congruent_branches));
        } else if !pass.reconstructed_branches.is_empty() {
            out.claim = disj(std::mem::take(&mut pass.reconstructed_branches));
        }
        pass.congruences()?;
        pass.literal_cells();
        out.binders.extend(pass.fresh);
        out.hyps.extend(pass.facts);
        if helpers {
            helpers::apply(self, goal, out, &generated)
        } else {
            Ok(out)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::term::int;

    #[test]
    fn substituted_option_payload_is_local_to_its_arm() {
        use crate::term::{app1,eq,Pat};
        let param=Bv::new("input");
        let local=Bv::new("x");
        let outside=Bv::new("x");
        let captured=|none| Body {
            params:vec![(param.id,Carrier::Option(Box::new(Carrier::Int)))],
            result:Carrier::Prop,
            term:Term::Match(Box::new(param.var()), vec![
                (Pat::Some(Some(local.clone())),eq(param.var(),app1("some",local.var()))),
                (Pat::None,none),
            ]),
        };
        let outer=BTreeSet::from([outside.id]);
        let body=applied_body(&captured(Term::True),vec![outside.var()],&outer).unwrap();
        let Term::Match(head,arms)=body else{panic!()};
        assert_eq!(*head,outside.var());
        let Pat::Some(Some(fresh))=&arms[0].0 else{panic!()};
        assert_ne!(fresh.id,local.id);
        assert_ne!(fresh.id,outside.id);
        assert_eq!(arms[0].1,eq(outside.var(),app1("some",fresh.var())));
        assert!(applied_body(&captured(local.var()),vec![outside.var()],&outer).is_none());
    }

    #[test]
    fn cancellation_requires_matching_mathematical_integer_literals() {
        let x = Bv::new("x").var();
        for (op, inverse) in [(Op::Add, Op::Sub), (Op::Sub, Op::Add)] {
            let input = |a: Term, b: Term| infix(op, infix(inverse, x.clone(), a), b);
            let mut good = input(int(3), int(3));
            cancel_shift(&mut good);
            assert_eq!(good, x);
            for mut bad in [
                input(int(2), int(3)),
                input(crate::term::nat(3), crate::term::nat(3)),
            ] {
                let original = bad.clone();
                cancel_shift(&mut bad);
                assert_eq!(bad, original);
            }
        }
        let y = Bv::new("y").var();
        let nested = |n: Term| {
            infix(
                Op::Sub,
                infix(Op::Add, x.clone(), infix(Op::Add, y.clone(), n)),
                int(1),
            )
        };
        let mut good = nested(int(1));
        cancel_shift(&mut good);
        assert_eq!(good, infix(Op::Add, x.clone(), y.clone()));
        let mut bad = nested(int(2));
        cancel_shift(&mut bad);
        assert_eq!(bad, nested(int(2)));
        for (op, n) in [(Op::Add, 63), (Op::Sub, 65)] {
            let mut shifted = eq(infix(op, x.clone(), int(1)), int(64));
            cancel_shift(&mut shifted);
            assert_eq!(shifted, eq(x.clone(), int(n)));
        }
        for op in [Op::Add, Op::Sub, Op::Mul] {
            let nested = |d| {
                infix(
                    Op::Mod,
                    infix(op, x.clone(), infix(Op::Mod, y.clone(), int(d))),
                    int(7),
                )
            };
            let mut good = nested(7);
            cancel_mod(&mut good);
            assert_eq!(
                good,
                infix(Op::Mod, infix(op, x.clone(), y.clone()), int(7))
            );
            let mut other = nested(5);
            cancel_mod(&mut other);
            assert_eq!(other, nested(5));
        }
    }

    #[test]
    fn literal_array_equality_requires_exact_length_and_every_corresponding_cell() {
        use crate::term::{seq_get, seq_len};
        let defs = DefinitionBodies::default();
        let base = Bv::new("base");
        let result = Bv::new("result");
        let sort = Carrier::List(Box::new(Carrier::Int));
        let cells = vec![int(7), int(9)];
        let goal = Goal {
            binders: [&base, &result]
                .into_iter()
                .map(|v| GoalBinder {
                    bv: v.clone(),
                    carrier: sort.clone(),
                    source: "test".into(),
                })
                .collect(),
            hyps: vec![],
            claim: eq(Term::ListLit(Carrier::Int, cells.clone()), result.var()),
        };
        let (mut pass, _) = Context::observe(&defs, &goal).unwrap();
        pass.branches(
            &result.var(),
            &sort,
            base.var(),
            &mut vec![],
            &goal.claim,
            &mut vec![],
            0,
        )
        .unwrap();
        assert_eq!(
            pass.reconstructed_branches,
            vec![conj(vec![
                eq(seq_len(base.var()), int(2)),
                eq(int(7), seq_get(base.var(), int(0))),
                eq(int(9), seq_get(base.var(), int(1)))
            ])]
        );
        let available = eq(Term::ListLit(Carrier::Int, cells), base.var());
        pass.registry.push((Term::Unit, base.var()));
        pass.known.push(imp(Term::False, available.clone()));
        let n = pass.facts.len();
        pass.literal_cells();
        assert_eq!(pass.facts.len(), n);
        pass.known.push(available);
        pass.literal_cells();
        assert_eq!(pass.facts[n].term, eq(seq_get(base.var(), int(0)), int(7)));
        assert_eq!(
            pass.facts[n + 1].term,
            eq(seq_get(base.var(), int(1)), int(9))
        );
    }

    #[test]
    fn a_quantified_let_can_use_its_own_index_only_under_its_binder() {
        let list = Bv::new("xs");
        let parameter = Bv::new("xs");
        let local = Bv::new("i");
        let value = Bv::new("byte");
        let lower = crate::term::le(int(0), local.var());
        let read = crate::term::seq_get(parameter.var(), local.var());
        let smaller = crate::term::lt(value.var(), int(128));
        let upper = Term::Ite(Box::new(lower), Box::new(smaller), Box::new(Term::True));
        let body = Term::Forall(
            local.clone(),
            Carrier::Int,
            Box::new(Term::Let(
                value.clone(),
                Carrier::Int,
                Box::new(read),
                Box::new(upper),
            )),
        );
        let outside = BTreeSet::from([list.id]);
        let mut subst = Substitute {
            locals: BTreeSet::new(),
            fuel: &mut Fuel(1000),
            env: BTreeMap::from([(parameter.id, list.var())]),
            forbidden: BTreeSet::new(),
            outer: &outside,
        };
        let Term::Forall(fresh, _, condition) = subst.copy(&body, 0).unwrap() else {
            panic!("expected quantified result")
        };
        assert_ne!(fresh.id, local.id);
        assert_eq!(
            *condition,
            imp(
                crate::term::le(int(0), fresh.var()),
                crate::term::lt(crate::term::seq_get(list.var(), fresh.var()), int(128))
            )
        );
        assert!(subst.copy(&value.var(), 0).is_err());
        assert!(subst.copy(&local.var(), 0).is_err());
        assert!(subst.copy(&fresh.var(), 0).is_err());
    }

    #[test]
    fn substitution_freshens_quantifiers_and_rejects_a_used_conditional_witness() {
        let argument = Bv::new("same");
        let parameter = Bv::new("same");
        let inner = Bv::new("same");
        let mut fuel = Fuel(1000);
        let outer = BTreeSet::from([argument.id]);
        let mut subst = Substitute {
            locals: BTreeSet::new(),
            fuel: &mut fuel,
            env: BTreeMap::from([(parameter.id, argument.var())]),
            forbidden: BTreeSet::new(),
            outer: &outer,
        };
        let body = Term::Forall(
            inner.clone(),
            Carrier::Int,
            Box::new(eq(parameter.var(), inner.var())),
        );
        let Term::Forall(chosen, _, p) = subst.copy(&body, 0).unwrap() else {
            panic!("lost quantifier")
        };
        assert_ne!(chosen.id, inner.id);
        assert_ne!(chosen.id, argument.id);
        assert_eq!(*p, eq(argument.var(), chosen.var()));
        let w = Bv::witness();
        let cond = Term::Dite(
            w.clone(),
            Box::new(Term::True),
            Box::new(int(4)),
            Box::new(w.var()),
        );
        assert!(subst.copy(&cond, 0).is_err());
    }
}
