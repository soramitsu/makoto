//! Check calls against a well-founded natural measure (m+1).toNat. Interned
//! symbols preserve exact equality of typed terms and scoped let values.
//! Unknown expressions receive distinct symbols. No specification body is used
//! to supply a value to a call that appears in a guard or a step.
use super::{Budget, Check, ARG, GUARD, LIMIT, MAX_NODES};
use crate::term::{Bid, Bv, Op, Term};
use makoto_core::QName;
use std::collections::{BTreeMap, HashMap};

type Key = usize;

#[derive(Clone, Hash, Eq, PartialEq)]
enum Symbol {
    Unknown,
    Var(Bid),
    Int(i128),
    Bin(Op, Key, Key),
    Not(Key),
    Len(Key),
    Get(Key, Key),
    Prefix(Key, Key, Key),
    Call(String, String, Vec<Key>),
}

#[derive(Clone, Copy)]
pub(super) enum Measure {
    Scalar(usize),
    Interval { high: usize, low: usize },
    Length(usize),
}

pub(super) struct Descent<'a> {
    own: &'a QName,
    measure: Measure,
    params: Vec<Key>,
    table: HashMap<Symbol, Key>,
    nodes: Vec<Symbol>,
    env: BTreeMap<Bid, Key>,
    facts: Vec<(Op, Key, Key)>,
    budget: Budget,
    pub calls: usize,
}

impl<'a> Descent<'a> {
    pub fn new(own: &'a QName, measure: Measure, params: &[Bv]) -> Self {
        let mut state = Self {
            own,
            measure,
            params: vec![],
            table: HashMap::new(),
            nodes: vec![],
            env: BTreeMap::new(),
            facts: vec![],
            budget: Budget { left: MAX_NODES },
            calls: 0,
        };
        for p in params {
            let id = state.intern(Symbol::Var(p.id));
            state.params.push(id);
            state.env.insert(p.id, id);
        }
        state
    }
    fn intern(&mut self, s: Symbol) -> Key {
        if s != Symbol::Unknown {
            if let Some(&id) = self.table.get(&s) {
                return id;
            }
            self.table.insert(s.clone(), self.nodes.len());
        }
        let id = self.nodes.len();
        self.nodes.push(s);
        id
    }
    fn number(&self, v: Key) -> Option<i128> {
        if let Symbol::Int(n) = self.nodes[v] {
            Some(n)
        } else {
            None
        }
    }

    fn assume(&mut self, k: Key, truth: bool, depth: usize) -> Check {
        self.budget.visit(depth)?;
        match self.nodes[k] {
            Symbol::Not(a) => self.assume(a, !truth, depth + 1)?,
            Symbol::Bin(Op::And, a, b) if truth => {
                self.assume(a, true, depth + 1)?;
                self.assume(b, true, depth + 1)?;
            }
            Symbol::Bin(op, a, b) => {
                let (op, l, r) = match (op, truth) {
                    (Op::Le, true) | (Op::Gt, false) => (Op::Le, a, b),
                    (Op::Lt, true) | (Op::Ge, false) => (Op::Lt, a, b),
                    (Op::Ge, true) | (Op::Lt, false) => (Op::Le, b, a),
                    (Op::Gt, true) | (Op::Le, false) => (Op::Lt, b, a),
                    (Op::Eq, true) | (Op::Ne, false) => (Op::Eq, a, b),
                    (Op::Ne, true) | (Op::Eq, false) => (Op::Ne, a, b),
                    _ => return Ok(()),
                };
                if self.facts.len() >= 256 {
                    return Err(LIMIT);
                }
                self.facts.push((op, l, r));
            }
            _ => {}
        }
        Ok(())
    }

    // Accept only exact known integer lower bounds or the inherent
    // nonnegativity of a list length. A nonzero fact strengthens 0 to 1.
    fn at_least(&self, k: Key, n: i128) -> bool {
        if let Some(v) = self.number(k) {
            return v >= n;
        }
        let mut lo = matches!(self.nodes[k], Symbol::Len(_)).then_some(0);
        let mut nonzero = false;
        for &(op, l, r) in &self.facts {
            let other = if r == k {
                l
            } else if l == k && matches!(op, Op::Eq | Op::Ne) {
                r
            } else {
                continue;
            };
            let Some(c) = self.number(other) else {
                continue;
            };
            let bound = match op {
                Op::Le | Op::Eq => c,
                Op::Lt => c.saturating_add(1),
                Op::Ne => {
                    nonzero |= c == 0;
                    continue;
                }
                _ => continue,
            };
            lo = Some(lo.map_or(bound, |old: i128| old.max(bound)));
        }
        lo.is_some_and(|v| v >= n || (nonzero && v == 0 && n == 1))
    }

    fn ordered(&self, l: Key, h: Key) -> bool {
        self.facts.iter().any(|&(op, a, b)| {
            (matches!(op, Op::Le | Op::Lt | Op::Eq) && a == l && b == h)
                || (op == Op::Eq && a == h && b == l)
        })
    }

    // Recognize base + d₁ + ... + dₙ, or subtraction for a receding
    // upper endpoint. Every d is nonnegative and at least one is positive.
    fn moved(&mut self, mut new: Key, old: Key, op: Op) -> Result<bool, &'static str> {
        let mut strict = false;
        for _ in 0..128 {
            if new == old {
                return Ok(strict);
            }
            let Symbol::Bin(bin, left, delta) = self.nodes[new] else {
                return Ok(false);
            };
            if bin != op || !self.at_least(delta, 0) {
                return Ok(false);
            }
            strict |= self.at_least(delta, 1);
            new = left;
        }
        Err(LIMIT)
    }

    fn descent(&mut self, args: &[Key]) -> Check {
        if args.len() != self.params.len() {
            return Err(ARG);
        }
        match self.measure {
            Measure::Scalar(i) => {
                let m = self.params[i];
                if let Symbol::Bin(Op::Div, n, d) = self.nodes[args[i]] {
                    if n != m || !self.number(d).is_some_and(|v| v >= 2) {
                        return Err(ARG);
                    }
                    // For m>0 and d>=2: 0 <= m / d < m. At zero the
                    // quotient stays zero, so mere nonnegativity is insufficient.
                    if !self.at_least(m, 1) {
                        return Err(GUARD);
                    }
                } else {
                    if !matches!(self.nodes[args[i]],Symbol::Bin(Op::Sub,x,c) if x==m && self.number(c).is_some_and(|v|v>0))
                    {
                        return Err(ARG);
                    }
                    if !self.at_least(m, 0) {
                        return Err(GUARD);
                    }
                }
            }
            Measure::Interval { high, low } => {
                let (hi, lo) = (self.params[high], self.params[low]);
                let new_hi = args[high];
                let new_lo = args[low];
                let shrinking = (new_lo == lo && self.moved(new_hi, hi, Op::Sub)?)
                    || (new_hi == hi && self.moved(new_lo, lo, Op::Add)?);
                if !shrinking {
                    return Err("interval endpoints do not strictly shrink");
                }
                let m = self.intern(Symbol::Bin(Op::Sub, hi, lo));
                if !self.ordered(lo, hi) && !self.at_least(m, 0) {
                    return Err("original interval has no proven nonnegative length");
                }
            }
            Measure::Length(i) => {
                let s = self.params[i];
                let Symbol::Prefix(base, start, end) = self.nodes[args[i]] else {
                    return Err("recursive sequence is not a shorter prefix");
                };
                let len = self.intern(Symbol::Len(s));
                if base != s || self.number(start) != Some(0) || !self.moved(end, len, Op::Sub)? {
                    return Err("recursive sequence is not a shorter prefix");
                }
                // Take(max(0,end)) of the same list starting at zero. A
                // nonempty list strictly shortens even when end is negative.
                if !self.at_least(len, 1) {
                    return Err("prefix recursion has no nonempty-list guard");
                }
            }
        }
        Ok(())
    }

    pub fn check_requires(&mut self, terms: &[Term]) -> Check {
        let mut guards = vec![];
        for t in terms {
            guards.push(self.walk(t, 0)?);
        }
        if self.calls != 0 {
            return Err("recursive call in countdown requires");
        }
        for k in guards {
            self.assume(k, true, 0)?;
        }
        Ok(())
    }

    fn scoped(&mut self, guard: Key, truth: bool, t: &Term, d: usize) -> Result<Key, &'static str> {
        let mark = self.facts.len();
        self.assume(guard, truth, d)?;
        let k = self.walk(t, d)?;
        self.facts.truncate(mark);
        Ok(k)
    }

    pub fn walk(&mut self, t: &Term, d: usize) -> Result<Key, &'static str> {
        self.budget.visit(d)?;
        let depth = d + 1;
        let node = match t {
            Term::Var(id) => {
                return Ok(self
                    .env
                    .get(id)
                    .copied()
                    .unwrap_or_else(|| self.intern(Symbol::Var(*id))))
            }
            Term::Int(n) => i128::try_from(n).map_or(Symbol::Unknown, Symbol::Int),
            Term::Not(a) => Symbol::Not(self.walk(a, depth)?),
            Term::Infix(op, a, b) => {
                let l = self.walk(a, depth)?;
                let r = self.walk(b, depth)?;
                Symbol::Bin(*op, l, r)
            }
            Term::Ite(c, a, b)
            | Term::CIte(_, c, a, b)
            | Term::Dite(_, c, a, b)
            | Term::CDite(_, _, c, a, b) => {
                let guard = self.walk(c, depth)?;
                self.scoped(guard, true, a, depth)?;
                self.scoped(guard, false, b, depth)?;
                Symbol::Unknown
            }
            Term::Let(b, _, v, body) => {
                let rhs = self.walk(v, depth)?;
                if self.env.insert(b.id, rhs).is_some() {
                    return Err("colliding countdown let binder");
                }
                let k = self.walk(body, depth)?;
                self.env.remove(&b.id);
                return Ok(k);
            }
            Term::App(head, args) => {
                let mut keys = vec![];
                for a in args {
                    keys.push(self.walk(a, depth)?);
                }
                match (&**head, keys.as_slice()) {
                    (Term::SpecFn { module, name }, _)
                        if &self.own.module == module && &self.own.name == name =>
                    {
                        self.descent(&keys)?;
                        self.calls += 1;
                        Symbol::Unknown
                    }
                    (Term::SpecFn { module, name }, _) => {
                        Symbol::Call(module.clone(), name.clone(), keys)
                    }
                    (Term::Const("Makoto.Seq.len"), [s]) => Symbol::Len(*s),
                    (Term::Const("Makoto.Seq.get"), [s, i]) => Symbol::Get(*s, *i),
                    (Term::Const("Makoto.Seq.subrange"), [s, a, b]) => Symbol::Prefix(*s, *a, *b),
                    _ => {
                        self.walk(head, depth)?;
                        Symbol::Unknown
                    }
                }
            }
            Term::SpecFn { module, name }
                if module == &self.own.module && name == &self.own.name =>
            {
                return Err("unapplied recursive function in declaration")
            }
            Term::Forall(b, _, a) | Term::Exists(b, _, a) => {
                if self.env.contains_key(&b.id) {
                    return Err("colliding countdown quantifier");
                }
                self.walk(a, depth)?;
                Symbol::Unknown
            }
            Term::BNot(a) | Term::Neg(a) | Term::Proj(a, _) => {
                self.walk(a, depth)?;
                Symbol::Unknown
            }
            Term::StructUpdate(a, _, b) => {
                self.walk(a, depth)?;
                self.walk(b, depth)?;
                Symbol::Unknown
            }
            Term::Match(s, arms) => {
                self.walk(s, depth)?;
                for (_, a) in arms {
                    self.walk(a, depth)?;
                }
                Symbol::Unknown
            }
            Term::ListLit(_, xs) => {
                for a in xs {
                    self.walk(a, depth)?;
                }
                Symbol::Unknown
            }
            Term::StructLit(_, fields) => {
                for (_, f) in fields {
                    self.walk(f, depth)?;
                }
                Symbol::Unknown
            }
            Term::Hole => return Err("unresolved term hole in countdown declaration"),
            Term::Const(_)
            | Term::SpecFn { .. }
            | Term::Ctor { .. }
            | Term::Nat(_)
            | Term::True
            | Term::False
            | Term::BTrue
            | Term::BFalse
            | Term::Unit
            | Term::Type(_)
            | Term::NoneLit(_) => Symbol::Unknown,
        };
        Ok(self.intern(node))
    }
}
