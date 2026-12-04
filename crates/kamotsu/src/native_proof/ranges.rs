//! Prove bounds of integer expressions directly in the source logic. Missing
//! bounds denote mathematical infinity. Overflow discards a bound.
use std::collections::{HashMap, HashSet};
use ukehi::term::{Carrier, Op, Term};
use ukehi::Goal;

#[derive(Default, Clone, Copy, PartialEq, Eq)]
struct Bounds {
    lo: Option<i128>,
    hi: Option<i128>,
}

impl Bounds {
    fn exact(n: i128) -> Self {
        Self {
            lo: Some(n),
            hi: Some(n),
        }
    }
    fn both(lo: i128, hi: i128) -> Self {
        Self {
            lo: Some(lo),
            hi: Some(hi),
        }
    }
    fn intersect(&mut self, other: Self) {
        self.lo = match (self.lo, other.lo) {
            (Some(a), Some(b)) => Some(a.max(b)),
            (a, b) => a.or(b),
        };
        self.hi = match (self.hi, other.hi) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (a, b) => a.or(b),
        };
    }
    fn negate(self) -> Self {
        Self {
            lo: self.hi.and_then(i128::checked_neg),
            hi: self.lo.and_then(i128::checked_neg),
        }
    }
    fn sum(self, b: Self) -> Self {
        Self {
            lo: self.lo.zip(b.lo).and_then(|(a, b)| a.checked_add(b)),
            hi: self.hi.zip(b.hi).and_then(|(a, b)| a.checked_add(b)),
        }
    }
    fn product(self, b: Self) -> Self {
        if self == Self::exact(0) || b == Self::exact(0) {
            return Self::exact(0);
        }
        let mut out = Self::default();
        if self.lo.is_some_and(|x| x >= 0) && b.lo.is_some_and(|x| x >= 0) {
            out.lo = self
                .lo
                .zip(b.lo)
                .and_then(|(a, b)| a.checked_mul(b))
                .or(Some(0));
        }
        if let (Some(al), Some(ah), Some(bl), Some(bh)) = (self.lo, self.hi, b.lo, b.hi) {
            if let (Some(a), Some(b), Some(c), Some(d)) = (
                al.checked_mul(bl),
                al.checked_mul(bh),
                ah.checked_mul(bl),
                ah.checked_mul(bh),
            ) {
                return Self::both(a.min(b).min(c).min(d), a.max(b).max(c).max(d));
            }
        }
        out
    }
    fn hull(self, b: Self) -> Self {
        Self {
            lo: self.lo.zip(b.lo).map(|(a, b)| a.min(b)),
            hi: self.hi.zip(b.hi).map(|(a, b)| a.max(b)),
        }
    }
}

#[derive(Clone, Copy, Eq, PartialEq, Hash)]
enum Key<'a> {
    Term(&'a Term),
    Length(&'a Term),
    Read(&'a Term, &'a Term),
}

fn key(t: &Term) -> Key<'_> {
    if let Term::App(f, args) = t {
        match (f.as_ref(), args.as_slice()) {
            (Term::Const("Makoto.Seq.len"), [s]) => return Key::Length(s),
            (Term::Const("Makoto.Seq.get"), [s, i]) => return Key::Read(s, i),
            _ => {}
        }
    }
    Key::Term(t)
}
#[derive(Clone, Copy)]
enum Upper {
    Length,
    Literal(i128),
}
#[derive(Clone, Copy)]
struct Elements {
    upper: Upper,
    interval: Bounds,
}

// Read the canonical positive invariant forall i:Int, 0<=i -> i<upper ->
// lo<=get(s,i) and get(s,i)<=hi. Both reads must name the same fixed list
// and the very same local index; the endpoint must be closed over i.
fn elements(t: &Term) -> Option<(&Term, Elements)> {
    let Term::Forall(i, Carrier::Int, body) = t else {
        return None;
    };
    let (seq, upper, lo, hi) = super::instances::cell_interval(i, body)?;
    // Only an outer variable or a projection of it, with bounded depth.
    let mut fixed = seq;
    for _ in 0..32 {
        match fixed {
            Term::Var(id) if *id != i.id => break,
            Term::Proj(parent, _) => fixed = parent,
            _ => return None,
        }
    }
    if !matches!(fixed,Term::Var(id) if *id!=i.id) {
        return None;
    }
    let upper = match upper {
        Term::Int(n) => Upper::Literal(i128::try_from(n).ok()?),
        t if matches!(key(t),Key::Length(s) if s==seq) => Upper::Length,
        _ => return None,
    };
    Some((
        seq,
        Elements {
            upper,
            interval: Bounds::both(lo, hi),
        },
    ))
}

struct Range<'a> {
    known: HashMap<Key<'a>, Bounds>,
    elements: HashMap<&'a Term, Vec<Elements>>,
    aliases: HashMap<ukehi::term::Bid, &'a Term>,
    facts: HashSet<&'a Term>,
    strict: HashSet<(Key<'a>, Key<'a>)>,
    fuel: usize,
}

impl<'a> Range<'a> {
    fn bounds(&mut self, t: &'a Term, d: usize) -> Bounds {
        if self.fuel == 0 || d >= 96 {
            return Bounds::default();
        }
        self.fuel -= 1;
        let mut out = match t {
            Term::Int(x) => i128::try_from(x).map(Bounds::exact).unwrap_or_default(),
            Term::Neg(a) => self.bounds(a, d + 1).negate(),
            Term::Infix(op, a, b) => {
                let a = self.bounds(a, d + 1);
                let b = self.bounds(b, d + 1);
                match op {
                    Op::Add => a.sum(b),
                    Op::Sub => a.sum(b.negate()),
                    Op::Mul => a.product(b),
                    Op::Mod if b.lo.is_some_and(|n| n > 0) => Bounds {
                        lo: Some(0),
                        hi: b.hi.and_then(|n| n.checked_sub(1)),
                    },
                    Op::Div if a.lo.is_some_and(|n| n >= 0) && b.lo.is_some_and(|n| n >= 1) => {
                        Bounds {
                            lo: Some(0),
                            hi: a.hi.zip(b.lo).map(|(n, k)| n / k),
                        }
                    }
                    _ => Bounds::default(),
                }
            }
            Term::Ite(_, a, b) | Term::CIte(Carrier::Int, _, a, b) => {
                self.bounds(a, d + 1).hull(self.bounds(b, d + 1))
            }
            Term::App(head, args) => match (head.as_ref(), args.as_slice()) {
                (
                    Term::Const(op @ ("Makoto.bor" | "Makoto.band" | "Makoto.bxor")),
                    [Term::Nat(w), s, left, right],
                ) => match (u32::try_from(w).ok(), s) {
                    (Some(1..=64), Term::BTrue | Term::BFalse) => {
                        let signed = *s == Term::BTrue;
                        let n = 1i128 << (u32::try_from(w).unwrap() - u32::from(signed));
                        let mut maximum = n - 1;
                        if *op == "Makoto.band" && !signed {
                            // Bitwise intersection cannot exceed either
                            // nonnegative operand, including a literal mask.
                            for operand in [left, right] {
                                let bound = self.bounds(operand, d + 1);
                                if bound.lo.is_some_and(|lo| lo >= 0) {
                                    if let Some(hi) = bound.hi {
                                        maximum = maximum.min(hi);
                                    }
                                }
                            }
                        }
                        if *op == "Makoto.bor" && !signed {
                            let a = self.bounds(left, d + 1);
                            let b = self.bounds(right, d + 1);
                            if a.lo.is_some_and(|v| v >= 0) && b.lo.is_some_and(|v| v >= 0) {
                                if let Some(hi) = a.hi.zip(b.hi).map(|(x, y)| x.max(y)) {
                                    if let Ok(v) = u128::try_from(hi) {
                                        // Both operands have zeroes above their highest
                                        // possible bit, so their OR has none there either.
                                        if let Some(pow) =
                                            1i128.checked_shl(128 - v.leading_zeros())
                                        {
                                            if let Some(mask) = pow.checked_sub(1) {
                                                maximum = maximum.min(mask);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        Bounds::both(if signed { -n } else { 0 }, maximum)
                    }
                    _ => Bounds::default(),
                },
                (Term::Const("Makoto.pow2"), [k]) => {
                    let b = self.bounds(k, d + 1);
                    let pow = |k: i128| 2i128.checked_pow(u32::try_from(k.max(0)).ok()?);
                    Bounds {
                        lo: b.lo.and_then(pow).or(Some(1)),
                        hi: b.hi.and_then(pow),
                    }
                }
                (Term::Const("Makoto.Seq.len"), [s]) => self.list(s, None, d + 1),
                (Term::Const("Makoto.Seq.get"), [s, i]) => self.list(s, Some(i), d + 1),
                _ => Bounds::default(),
            },
            _ => Bounds::default(),
        };
        if let Some(b) = self.known.get(&key(t)) {
            out.intersect(*b);
        }
        out
    }
    // Follow only unconditional equalities between an outer value and a
    // definition. For records, a projection of a constructor is its field.
    // Stop at a fixed depth so cyclic premise equalities cannot loop.
    fn resolve(&self, t: &'a Term, depth: usize) -> Option<&'a Term> {
        if depth >= 24 {
            return None;
        }
        match t {
            Term::Var(id) => match self.aliases.get(id) {
                Some(v) => self.resolve(v, depth + 1),
                None => Some(t),
            },
            Term::Proj(base, field) => {
                let record = self.resolve(base, depth + 1).unwrap_or(base);
                let Term::StructLit(_, fields) = record else {
                    return None;
                };
                let mut matching = fields.iter().filter(|(k, _)| k == field);
                let value = &matching.next()?.1;
                if matching.next().is_some() {
                    return None;
                }
                self.resolve(value, depth + 1).or(Some(value))
            }
            _ => Some(t),
        }
    }

    // A set on a list preserves its length for every integer index. Its
    // read at j is either the original read at j or the replacement, even
    // when the write or read is outside the list. A borrowed projection key
    // allows this recursive lookup without copying any source term.
    fn list(&mut self, s: &'a Term, i: Option<&'a Term>, d: usize) -> Bounds {
        if self.fuel == 0 || d >= 96 {
            return Bounds::default();
        }
        self.fuel -= 1;
        let resolved = self.resolve(s, 0).filter(|v| !std::ptr::eq(*v, s));
        let mut result = if let Some(v) = resolved {
            self.list(v, i, d + 1)
        } else {
            match s {
                Term::Ite(_, a, b) | Term::CIte(Carrier::List(_), _, a, b) => {
                    let left = self.list(a, i, d + 1);
                    left.hull(self.list(b, i, d + 1))
                }

                Term::App(f, args) => match (f.as_ref(), args.as_slice(), i) {
                    (Term::Const("Makoto.Seq.update"), [base, _, _], None) => {
                        self.list(base, None, d + 1)
                    }
                    (Term::Const("Makoto.Seq.update"), [base, _, v], Some(j)) => {
                        let old = self.list(base, Some(j), d + 1);
                        old.hull(self.bounds(v, d + 1))
                    }
                    (Term::Const("List.replicate"), [Term::Nat(n), _], None) => {
                        i128::try_from(n).map(Bounds::exact).unwrap_or_default()
                    }
                    (Term::Const("List.replicate"), [Term::Nat(n), v], Some(j)) => {
                        let len = i128::try_from(n).ok();
                        let idx = self.bounds(j, d + 1);
                        let value = self.bounds(v, d + 1);
                        if idx.lo.is_some_and(|k| k >= 0)
                            && idx.hi.zip(len).is_some_and(|(k, n)| k < n)
                        {
                            value
                        } else {
                            value.hull(Bounds::exact(0))
                        }
                    }
                    _ => Bounds::default(),
                },
                Term::ListLit(_, xs) if i.is_none() => Bounds::exact(xs.len() as i128),
                Term::ListLit(Carrier::Int, xs) if !xs.is_empty() => {
                    let idx = self.bounds(i.expect("read index"), d + 1);
                    let n = xs.len() as i128;
                    let lo = idx.lo.unwrap_or(0).clamp(0, n) as usize;
                    let end = idx
                        .hi
                        .and_then(|v| v.checked_add(1))
                        .unwrap_or(n)
                        .clamp(0, n) as usize;
                    let mut r = if idx.lo.is_none_or(|v| v < 0) || idx.hi.is_none_or(|v| v >= n) {
                        Some(Bounds::exact(0))
                    } else {
                        None
                    };
                    for x in xs.get(lo..end).unwrap_or_default() {
                        let b = self.bounds(x, d + 1);
                        r = Some(r.map_or(b, |r| r.hull(b)));
                    }
                    r.unwrap_or_default()
                }
                _ => Bounds::default(),
            }
        };
        let projection = if let Some(j) = i {
            if self.elements.contains_key(s) {
                let index = self.bounds(j, d + 1);
                let length = self.list(s, None, d + 1);
                for rule in &self.elements[s] {
                    if self.fuel == 0 {
                        break;
                    }
                    self.fuel -= 1;
                    let within = match rule.upper {
                        Upper::Length => {
                            index.lo.is_some_and(|lo| lo >= 0)
                                && (self.strict.contains(&(key(j), Key::Length(s)))
                                    || index.hi.zip(length.lo).is_some_and(|(i, n)| i < n))
                        }
                        Upper::Literal(n) => {
                            index.lo.is_some_and(|lo| lo >= 0) && index.hi.is_some_and(|i| i < n)
                        }
                    };
                    if within {
                        result.intersect(rule.interval);
                    } else if matches!(rule.upper, Upper::Length)
                        || matches!(rule.upper,Upper::Literal(n) if length.hi.is_some_and(|l|l<=n))
                    {
                        result.intersect(rule.interval.hull(Bounds::exact(0)));
                    }
                }
            }
            Key::Read(s, j)
        } else {
            result.intersect(Bounds {
                lo: Some(0),
                hi: None,
            });
            Key::Length(s)
        };
        if let Some(b) = self.known.get(&projection) {
            result.intersect(*b);
        }
        result
    }
    fn learn(&mut self, t: &'a Term) {
        let (op, a, b) = match t {
            Term::Infix(op, a, b) => (*op, a, b),
            Term::Not(p) => match p.as_ref() {
                Term::Infix(Op::Ne, a, b) => (Op::Eq, a, b),
                _ => return,
            },
            _ => return,
        };
        let (a, b, delta) = match op {
            Op::Le | Op::Lt | Op::Eq => (a.as_ref(), b.as_ref(), i128::from(op == Op::Lt)),
            Op::Ge | Op::Gt => (b.as_ref(), a.as_ref(), i128::from(op == Op::Gt)),
            _ => return,
        };
        let (x, y) = (self.bounds(a, 0), self.bounds(b, 0));
        self.known.entry(key(a)).or_default().intersect(Bounds {
            hi: y.hi.and_then(|n| n.checked_sub(delta)),
            lo: if op == Op::Eq { y.lo } else { None },
        });
        self.known.entry(key(b)).or_default().intersect(Bounds {
            lo: x.lo.and_then(|n| n.checked_add(delta)),
            hi: if op == Op::Eq { x.hi } else { None },
        });
    }
    fn proves(&mut self, t: &'a Term, d: usize) -> bool {
        if self.fuel == 0 || d >= 96 {
            return false;
        }
        self.fuel -= 1;
        if t == &Term::True || self.facts.contains(t) {
            return true;
        }
        let Term::Infix(op, a, b) = t else {
            return false;
        };
        if *op == Op::And {
            return self.proves(a, d + 1) && self.proves(b, d + 1);
        }
        if *op == Op::Or {
            return self.proves(a, d + 1) || self.proves(b, d + 1);
        }
        if a == b {
            return matches!(op, Op::Le | Op::Ge | Op::Eq | Op::Iff | Op::Imp);
        }
        let x = self.bounds(a, d + 1);
        let y = self.bounds(b, d + 1);
        let xy = x.hi.zip(y.lo);
        let yx = y.hi.zip(x.lo);
        match op {
            Op::Le => xy.is_some_and(|(a, b)| a <= b),
            Op::Lt => xy.is_some_and(|(a, b)| a < b),
            Op::Ge => yx.is_some_and(|(a, b)| a <= b),
            Op::Gt => yx.is_some_and(|(a, b)| a < b),
            Op::Eq => x.lo.is_some() && x.lo == x.hi && x == y,
            Op::Ne => xy.is_some_and(|(a, b)| a < b) || yx.is_some_and(|(a, b)| a < b),
            _ => false,
        }
    }
}

fn collect(goal: &Goal) -> Result<(Range<'_>, Vec<&Term>), bool> {
    let mut ev = Range {
        known: HashMap::new(),
        elements: HashMap::new(),
        aliases: HashMap::new(),
        facts: HashSet::new(),
        strict: HashSet::new(),
        fuel: 110_000,
    };
    let mut facts = Vec::new();
    let mut pending: Vec<_> = goal.hyps.iter().map(|h| &h.term).collect();
    while let Some(t) = pending.pop() {
        if facts.len() + pending.len() > 4096 {
            return Err(false);
        }
        if t == &Term::False {
            return Err(true);
        }
        if let Term::Infix(Op::And, a, b) = t {
            pending.extend([a.as_ref(), b.as_ref()]);
        } else {
            facts.push(t);
            ev.facts.insert(t);
            if let Term::Infix(Op::Eq, a, b) = t {
                match (a.as_ref(), b.as_ref()) {
                    (Term::Var(x), Term::Var(y)) if x != y => {
                        let (id, val) = if x > y { (x, b) } else { (y, a) };
                        ev.aliases.entry(*id).or_insert(val);
                    }
                    (Term::Var(x), _) => {
                        ev.aliases.entry(*x).or_insert(b);
                    }
                    (_, Term::Var(x)) => {
                        ev.aliases.entry(*x).or_insert(a);
                    }
                    _ => {}
                }
            }
            match t {
                Term::Infix(Op::Lt, a, b) => {
                    ev.strict.insert((key(a), key(b)));
                }
                Term::Infix(Op::Gt, a, b) => {
                    ev.strict.insert((key(b), key(a)));
                }
                _ => {}
            }
            if let Some((seq, rule)) = elements(t) {
                ev.elements.entry(seq).or_default().push(rule);
            }
        }
    }
    Ok((ev, facts))
}

pub(super) fn argument_box<'a>(goal: &'a Goal, terms: &'a [Term]) -> Option<Vec<(i128, i128)>> {
    let (mut ev, facts) = collect(goal).ok()?;
    for _ in 0..3 {
        for t in facts.iter().rev() {
            ev.learn(t);
        }
    }
    terms
        .iter()
        .map(|t| {
            let b = ev.bounds(t, 0);
            let lo = b.lo?;
            let hi = b.hi?;
            (lo <= hi).then_some((lo, hi))
        })
        .collect()
}

pub(super) fn establish(goal: &Goal) -> bool {
    let (mut ev, facts) = match collect(goal) {
        Ok(result) => result,
        Err(verdict) => return verdict,
    };
    for _ in 0..3 {
        for t in facts.iter().rev() {
            ev.learn(t);
        }
        if ev.proves(&goal.claim, 0) {
            return true;
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;
    use ukehi::term::{and, app, eq, imp, infix, int, le, lt, nat, seq_get, Bv};
    use ukehi::Hyp;
    fn accepts(assume: Term, claim: Term) -> bool {
        establish(&Goal {
            binders: vec![],
            hyps: vec![Hyp {
                origin: String::new(),
                term: assume,
            }],
            claim,
        })
    }
    #[test]
    fn unsigned_intersection_respects_a_proved_nonnegative_operand() {
        let x = Bv::new("byte").var();
        let masked = app(
            Term::Const("Makoto.band"),
            vec![nat(8), Term::BFalse, x.clone(), int(127)],
        );
        let negated_disequality = ukehi::term::not(infix(Op::Ne, x.clone(), int(1)));
        assert!(accepts(negated_disequality, le(masked.clone(), int(1))));
        assert!(!accepts(
            ukehi::term::not(eq(x.clone(), int(1))),
            le(masked.clone(), int(1))
        ));
        assert!(accepts(Term::True, le(masked.clone(), int(127))));
        assert!(!accepts(eq(x, int(-1)), le(masked, int(126))));
    }

    #[test]
    fn true_bounds_preserve_negative_factors_and_total_reads() {
        let x = Bv::new("x").var();
        let y = Bv::new("y").var();
        let facts = and(
            and(le(int(-9), x.clone()), le(x.clone(), int(3))),
            and(le(int(-2), y.clone()), le(y.clone(), int(6))),
        );
        let prod = infix(Op::Mul, x.clone(), y.clone());
        assert!(accepts(facts.clone(), le(int(-54), prod.clone())));
        assert!(!accepts(facts, lt(int(-54), prod)));
        let list = app(Term::Const("List.replicate"), vec![nat(2), int(7)]);
        assert!(accepts(
            le(x.clone(), int(1)),
            le(int(0), seq_get(list.clone(), x.clone()))
        ));
        assert!(!accepts(
            le(x.clone(), int(1)),
            eq(seq_get(list.clone(), x.clone()), int(7))
        ));
        assert!(accepts(
            and(le(int(0), x.clone()), lt(x.clone(), int(2))),
            eq(seq_get(list, x), int(7))
        ));
    }
    #[test]
    fn updates_preserve_length_and_a_read_can_see_either_original_or_replacement() {
        let s = Bv::new("s").var();
        let i = Bv::new("i").var();
        let j = Bv::new("j").var();
        let updated = app(Term::Const("Makoto.Seq.update"), vec![s.clone(), i, int(7)]);
        let old = seq_get(s.clone(), j.clone());
        let new = seq_get(updated.clone(), j);
        let facts = and(eq(ukehi::term::seq_len(s), int(6)), eq(old, int(-3)));
        assert!(accepts(
            facts.clone(),
            eq(ukehi::term::seq_len(updated), int(6))
        ));
        assert!(accepts(
            facts.clone(),
            and(le(int(-3), new.clone()), le(new.clone(), int(7)))
        ));
        assert!(!accepts(facts.clone(), eq(new.clone(), int(7))));
        assert!(!accepts(facts, le(new, int(6))));
        let past_end = app(
            Term::Const("Makoto.Seq.update"),
            vec![Term::ListLit(Carrier::Int, vec![int(4)]), int(1), int(90)],
        );
        assert!(!accepts(Term::True, eq(seq_get(past_end, int(1)), int(90))));
    }
    #[test]
    fn bounded_universal_reads_respect_their_list_index_endpoint_and_default() {
        use ukehi::term::{conj, seq_len};
        let s = Bv::new("s").var();
        let other = Bv::new("s").var();
        let j = Bv::new("i").var();
        let i = Bv::new("i");
        let invariant = |second: Term, inner_index: Term, end: Term| {
            Term::Forall(
                i.clone(),
                Carrier::Int,
                Box::new(imp(
                    le(int(0), i.var()),
                    imp(
                        lt(i.var(), end),
                        and(
                            le(int(2), seq_get(s.clone(), i.var())),
                            le(seq_get(second, inner_index), int(8)),
                        ),
                    ),
                )),
            )
        };
        let hi = le(seq_get(s.clone(), j.clone()), int(8));
        let lo = le(int(2), seq_get(s.clone(), j.clone()));
        let exact = invariant(s.clone(), i.var(), seq_len(s.clone()));
        assert!(accepts(exact.clone(), hi.clone()));
        assert!(!accepts(exact.clone(), lo.clone()));
        assert!(accepts(
            conj(vec![
                exact,
                le(int(0), j.clone()),
                lt(j.clone(), seq_len(s.clone()))
            ]),
            lo
        ));
        for bad in [
            invariant(other, i.var(), int(3)),
            invariant(s.clone(), j.clone(), int(3)),
            invariant(s.clone(), i.var(), int(1)),
        ] {
            assert!(!accepts(and(bad, eq(j.clone(), int(2))), hi.clone()));
        }
        let bounded = invariant(s.clone(), i.var(), int(4));
        assert!(!accepts(bounded.clone(), hi.clone()));
        assert!(accepts(and(bounded, le(seq_len(s), int(4))), hi));
    }
    #[test]
    fn unconditional_list_and_record_aliases_preserve_ranges_across_both_conditional_arms() {
        let list = |v| Term::ListLit(Carrier::Int, vec![int(v); 2]);
        let choose = eq(Bv::new("which").var(), int(1));
        let conditional = Term::Ite(Box::new(choose), Box::new(list(3)), Box::new(list(7)));
        let c = Carrier::Named {
            module: "tests".into(),
            name: "R".into(),
        };
        let record = Bv::new("r").var();
        let projection = Term::Proj(Box::new(record.clone()), "field".into());
        let alias = eq(
            record,
            Term::StructLit(c, vec![("field".into(), conditional)]),
        );
        assert!(accepts(
            alias.clone(),
            eq(ukehi::term::seq_len(projection.clone()), int(2))
        ));
        assert!(accepts(
            alias.clone(),
            le(seq_get(projection.clone(), int(0)), int(7))
        ));
        assert!(!accepts(
            alias.clone(),
            eq(seq_get(projection.clone(), int(0)), int(3))
        ));
        assert!(!accepts(
            imp(Term::False, alias),
            le(seq_get(projection, int(0)), int(7))
        ));
    }

    #[test]
    fn checked_overflow_and_guarded_or_negative_premises_never_strengthen_bounds() {
        let x = Bv::new("x").var();
        let y = Bv::new("y").var();
        assert!(!accepts(
            imp(eq(x.clone(), int(2)), le(y.clone(), int(9))),
            le(y.clone(), int(9))
        ));
        let sum = infix(Op::Add, x.clone(), int(i128::MAX));
        assert!(!accepts(
            le(x.clone(), int(1)),
            le(sum.clone(), int(i128::MAX))
        ));
        assert!(!accepts(Term::True, le(sum, int(i128::MAX))));
        let mask = app(Term::Const("Makoto.bor"), vec![nat(8), Term::BTrue, x, y]);
        assert!(accepts(Term::True, le(int(-128), mask.clone())));
        assert!(!accepts(Term::True, le(int(0), mask)));
    }
}
