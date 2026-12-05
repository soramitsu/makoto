//! A structural induction for codecs whose recursive input consumes one byte.
//! For nonnegative v the width W(v) is 1 or 1+W(v/r). Both interpretations
//! agree on [at,at+W(v)). In the latter case the recursive child is strictly
//! smaller and its interval is exactly the tail of the parent's interval.
//! The fixed-width version uses w=0 or w-1 and has an empty base interval.
use super::{args, bin, element_range, integer};
use crate::term::{infix, int, Bid, Carrier, Op, Term};
use crate::DefinitionBodies;
use std::collections::{BTreeSet, HashSet};

fn cond(t: &Term) -> Option<(&Term, &Term, &Term)> {
    match t {
        Term::Ite(p, a, b)
        | Term::CIte(_, p, a, b)
        | Term::Dite(_, p, a, b)
        | Term::CDite(_, _, p, a, b) => Some((p, a, b)),
        _ => None,
    }
}
fn call(t: &Term) -> Option<(&str, &str, &[Term])> {
    let Term::App(f, xs) = t else {
        return None;
    };
    let Term::SpecFn { module, name } = f.as_ref() else {
        return None;
    };
    Some((module, name, xs))
}
fn groups(defs: &DefinitionBodies, m: &str, n: &str) -> Option<i128> {
    let f = defs.recursive_body(m, n)?;
    let [(v, Carrier::Int)] = f.params.as_slice() else {
        return None;
    };
    let v = Term::Var(*v);
    let (domain, yes, default) = cond(&f.term)?;
    if f.result != Carrier::Int
        || domain != &infix(Op::Ge, v.clone(), int(0))
        || integer(default) != Some(0)
    {
        return None;
    }
    let (test, one, step) = cond(yes)?;
    let (left, radix) = bin(test, Op::Lt)?;
    let radix = integer(radix)?;
    let (one2, child) = bin(step, Op::Add)?;
    let (module, name, xs) = call(child)?;
    (left == &v
        && radix >= 2
        && integer(one) == Some(1)
        && integer(one2) == Some(1)
        && module == m
        && name == n
        && xs == [infix(Op::Div, v, int(radix))])
    .then_some(radix)
}

#[derive(Clone, Copy)]
enum Width {
    Group(i128),
    Fixed,
}
struct Step<'a> {
    name: (&'a str, &'a str),
    list: Term,
    at: Term,
    value: Term,
    width: Width,
    step: bool,
    fuel: usize,
    ranges: BTreeSet<(i128, i128)>,
}
impl Step<'_> {
    // A term interpreted equally on the two lists. Every occurrence of the
    // differing list is consumed by one of the explicit observations below.
    fn same(&mut self, t: &Term, loc: &mut HashSet<Bid>, d: usize) -> bool {
        if d > 64 || self.fuel == 0 {
            return false;
        }
        self.fuel -= 1;
        let rec = |v: &Term, s: &mut Self, env: &mut HashSet<Bid>| s.same(v, env, d + 1);
        match t {
            Term::Var(id) => loc.contains(id) || *t == self.at || *t == self.value,
            Term::Int(_)
            | Term::Nat(_)
            | Term::True
            | Term::False
            | Term::BTrue
            | Term::BFalse
            | Term::Const(_)
            | Term::Unit
            | Term::Ctor { .. } => true,
            Term::Not(x) | Term::BNot(x) | Term::Neg(x) | Term::Proj(x, _) => rec(x, self, loc),
            Term::Infix(_, a, b) => rec(a, self, loc) && rec(b, self, loc),
            Term::App(f, xs) => {
                if matches!(f.as_ref(), Term::Const("Makoto.Seq.len"))
                    && xs.as_slice() == [self.list.clone()]
                {
                    return true;
                }
                if matches!(f.as_ref(), Term::Const("Makoto.Seq.get"))
                    && xs.as_slice() == [self.list.clone(), self.at.clone()]
                {
                    return self.step || matches!(self.width, Width::Group(_));
                }
                if let Some((m, n, actuals)) = call(t) {
                    if (m, n) == self.name {
                        let next = match self.width {
                            Width::Group(r) => infix(Op::Div, self.value.clone(), int(r)),
                            Width::Fixed => infix(Op::Sub, self.value.clone(), int(1)),
                        };
                        return self.step
                            && actuals
                                == [
                                    self.list.clone(),
                                    infix(Op::Add, self.at.clone(), int(1)),
                                    next,
                                ];
                    }
                }
                matches!(f.as_ref(), Term::Const(_) | Term::SpecFn { .. })
                    && xs.iter().all(|x| rec(x, self, loc))
            }
            Term::Forall(..) => {
                if let Some((list, lo, hi)) = element_range(t) {
                    if *list == self.list {
                        self.ranges.insert((lo, hi));
                        return self.ranges.len() <= 4;
                    }
                }
                false
            }
            Term::Let(b, _, v, body) => {
                if b.var() == self.list
                    || b.var() == self.value
                    || b.var() == self.at
                    || !rec(v, self, loc)
                    || !loc.insert(b.id)
                {
                    return false;
                }
                let valid = rec(body, self, loc);
                loc.remove(&b.id);
                valid
            }
            Term::Ite(..) | Term::CIte(..) | Term::Dite(..) | Term::CDite(..) => {
                if let Term::Dite(v, ..) | Term::CDite(_, v, ..) = t {
                    if v.var() == self.list
                        || v.var() == self.at
                        || v.var() == self.value
                        || loc.contains(&v.id)
                    {
                        return false;
                    }
                    // The proof binder is never admitted as a shared data value.
                }
                let (test, a, b) = cond(t).unwrap();
                let split = match self.width {
                    Width::Group(r) => infix(Op::Lt, self.value.clone(), int(r)),
                    Width::Fixed => infix(Op::Eq, self.value.clone(), int(0)),
                };
                if *test == split {
                    return rec(if self.step { b } else { a }, self, loc);
                }
                rec(test, self, loc) && rec(a, self, loc) && rec(b, self, loc)
            }
            _ => false,
        }
    }
}
fn coverage(
    defs: &DefinitionBodies,
    m: &str,
    n: &str,
    w: Width,
    result: Carrier,
) -> Option<BTreeSet<(i128, i128)>> {
    let f = defs.recursive_body(m, n)?;
    let [(s, Carrier::List(el)), (at, Carrier::Int), (v, Carrier::Int)] = f.params.as_slice()
    else {
        return None;
    };
    if **el != Carrier::Int || f.result != result {
        return None;
    }
    let mut ranges = BTreeSet::new();
    for step in [false, true] {
        let mut walk = Step {
            name: (m, n),
            list: Term::Var(*s),
            at: Term::Var(*at),
            value: Term::Var(*v),
            width: w,
            step,
            fuel: 1024,
            ranges: BTreeSet::new(),
        };
        if !walk.same(&f.term, &mut HashSet::new(), 0) {
            return None;
        }
        ranges.extend(walk.ranges);
    }
    Some(ranges)
}

// The wrapper's common guard can use the list length. It cannot inspect
// any element; all element dependencies must occur in the two checked arms.
fn unaffected(t: &Term, list: &Term, fuel: &mut usize) -> bool {
    if *fuel == 0 {
        return false;
    }
    *fuel -= 1;
    if matches!(args(t,"Makoto.Seq.len"),Some([s]) if s==list) {
        return true;
    }
    match t {
        Term::Var(_) => t != list,
        Term::Int(_) | Term::True | Term::False | Term::BTrue | Term::BFalse => true,
        Term::Infix(_, a, b) => unaffected(a, list, fuel) && unaffected(b, list, fuel),
        Term::Not(v) | Term::Neg(v) => unaffected(v, list, fuel),
        _ => false,
    }
}

impl DefinitionBodies {
    /// A fixed-width integer recurrence reads only [at, at+width) when
    /// 0 <= width, lengths agree, and the whole element domains hold.
    pub fn fixed_width_ranges(&self, module: &str, name: &str) -> Option<BTreeSet<(i128, i128)>> {
        coverage(self, module, name, Width::Fixed, Carrier::Int)
    }

    /// A positive application of this wrapper is stable when the two lists
    /// share their length, agree at each index in [at,end), and both satisfy
    /// the returned complete element domains. Requires 0≤at≤end≤len and v≥0.
    /// The wrapper's formal positions are list, at, end, mode and value.
    pub fn encoded_prefix_ranges(&self, m: &str, n: &str) -> Option<BTreeSet<(i128, i128)>> {
        let f = self.declaration_body(m, n)?;
        let [(s, Carrier::List(el)), (at, Carrier::Int), (end, Carrier::Int), (mode, Carrier::Bool), (v, Carrier::Int)] =
            f.params.as_slice()
        else {
            return None;
        };
        if **el != Carrier::Int || f.result != Carrier::Prop {
            return None;
        }
        let (s, at, end, mode, v) = (
            Term::Var(*s),
            Term::Var(*at),
            Term::Var(*end),
            Term::Var(*mode),
            Term::Var(*v),
        );
        let (common, branches) = bin(&f.term, Op::And)?;
        if !unaffected(common, &s, &mut 256) {
            return None;
        }
        let (variable, fixed) = bin(branches, Op::And)?;
        let (test, variable) = bin(variable, Op::Imp)?;
        let (no, fixed) = bin(fixed, Op::Imp)?;
        if *test != infix(Op::Eq, mode, Term::BTrue)
            || !matches!(no,Term::Not(p) if p.as_ref()==test)
        {
            return None;
        }
        let (var_end, var_pred) = bin(variable, Op::And)?;
        let (a, rhs) = bin(var_end, Op::Eq)?;
        let (p, len) = bin(rhs, Op::Add)?;
        if *a != end || *p != at {
            return None;
        }
        let (wm, wn, wargs) = call(len)?;
        if wargs != [v.clone()] {
            return None;
        }
        let radix = groups(self, wm, wn)?;
        let (vm, vn, va) = call(var_pred)?;
        if va != [s.clone(), at.clone(), v.clone()] {
            return None;
        }
        let mut ranges = coverage(self, vm, vn, Width::Group(radix), Carrier::Prop)?;
        let (fixed_end, pred) = bin(fixed, Op::And)?;
        let (a, rhs) = bin(fixed_end, Op::Eq)?;
        let (p, len) = bin(rhs, Op::Add)?;
        let width = integer(len)?;
        if *a != end || *p != at || width < 0 {
            return None;
        }
        let (read, compare) = bin(pred, Op::Eq)?;
        if *compare != v {
            return None;
        }
        let (fm, fn_, fa) = call(read)?;
        if fa != [s, at, int(width)] {
            return None;
        }
        ranges.extend(coverage(self, fm, fn_, Width::Fixed, Carrier::Int)?);
        Some(ranges)
    }
}

// Normalize just the verifier's bounded comparison-chain encoding
// `let a=0; let b=at; let c=len(s); if a<=b then b<c else False`.
// Each let has its usual nonrecursive scope. Used conditional proof witnesses
// and variables outside the exact three declaration parameters are rejected.
fn range_check(
    t: &Term,
    params: &[Bid],
    aliases: &mut Vec<(Bid, Term)>,
    fuel: &mut usize,
) -> Option<Term> {
    *fuel = fuel.checked_sub(1)?;
    let re = |v: &Term, a: &mut Vec<(Bid, Term)>, f: &mut usize| range_check(v, params, a, f);
    match t {
        Term::Var(i) => aliases
            .iter()
            .rev()
            .find(|(j, _)| i == j)
            .map(|(_, x)| x.clone())
            .or_else(|| params.contains(i).then(|| t.clone())),
        Term::Int(_) | Term::False => Some(t.clone()),
        Term::Infix(op @ (Op::Le | Op::Lt | Op::And), a, b) => {
            Some(infix(*op, re(a, aliases, fuel)?, re(b, aliases, fuel)?))
        }
        Term::App(f, args) if f.as_ref() == &Term::Const("Makoto.Seq.len") && args.len() == 1 => {
            Some(crate::term::seq_len(re(&args[0], aliases, fuel)?))
        }
        Term::Let(b, Carrier::Int, x, body)
            if !params.contains(&b.id) && !aliases.iter().any(|(id, _)| *id == b.id) =>
        {
            let v = re(x, aliases, fuel)?;
            aliases.push((b.id, v));
            let result = re(body, aliases, fuel);
            aliases.pop();
            result
        }
        _ => {
            let (c, a, b) = cond(t)?;
            if b != &Term::False {
                return None;
            }
            if let Term::Dite(w, ..) | Term::CDite(_, w, ..) = t {
                if params.contains(&w.id) || aliases.iter().any(|(id, _)| *id == w.id) {
                    return None;
                }
            }
            Some(crate::term::and(
                re(c, aliases, fuel)?,
                re(a, aliases, fuel)?,
            ))
        }
    }
}

impl DefinitionBodies {
    /// An exact canonical base-r byte encoding. A true application consumes
    /// the low digit and, under the continuation marker, recurses on v/r.
    /// This test is stronger than the independence theorem's body walk.
    pub fn radix_codec_radix(&self, m: &str, n: &str) -> Option<i128> {
        use crate::term::{and, eq, le, lt, seq_get, seq_len};
        let f = self.recursive_body(m, n)?;
        let [(s, Carrier::List(el)), (at, Carrier::Int), (v, Carrier::Int)] = f.params.as_slice()
        else {
            return None;
        };
        if **el != Carrier::Int || f.result != Carrier::Prop {
            return None;
        }
        let ids = [*s, *at, *v];
        let (s, at, v) = (Term::Var(*s), Term::Var(*at), Term::Var(*v));
        let (guard, body, default) = cond(&f.term)?;
        if default != &Term::False {
            return None;
        }
        let (elements, nonnegative) = bin(guard, Op::And)?;
        let (list, _, _) = element_range(elements)?;
        if list != &s || *nonnegative != infix(Op::Ge, v.clone(), int(0)) {
            return None;
        }
        let (bounds, step, no) = cond(body)?;
        if no != &Term::False
            || range_check(bounds, &ids, &mut Vec::new(), &mut 64)?
                != and(le(int(0), at.clone()), lt(at.clone(), seq_len(s.clone())))
        {
            return None;
        }
        let (test, base, more) = cond(step)?;
        let (left, r) = bin(test, Op::Lt)?;
        let r = integer(r)?;
        if r < 2 || *left != v || *base != eq(seq_get(s.clone(), at.clone()), v.clone()) {
            return None;
        }
        let (digit, child, stop) = cond(more)?;
        if stop != &Term::False
            || *digit
                != eq(
                    seq_get(s.clone(), at.clone()),
                    infix(Op::Add, int(r), infix(Op::Mod, v.clone(), int(r))),
                )
        {
            return None;
        }
        let (cm, cn, args) = call(child)?;
        (cm == m && cn == n && args == [s, infix(Op::Add, at, int(1)), infix(Op::Div, v, int(r))])
            .then_some(r)
    }

    /// Return the actual compact-codec predicate selected by a checked
    /// wrapper. Its signature is (List Int, Int offset, Int value) -> Prop.
    pub fn prefix_codec(&self, m: &str, n: &str) -> Option<(String, String)> {
        self.encoded_prefix_ranges(m, n)?;
        let f = self.declaration_body(m, n)?;
        let (_, branches) = bin(&f.term, Op::And)?;
        let (yes, _) = bin(branches, Op::And)?;
        let (_, body) = bin(yes, Op::Imp)?;
        let (_, codec) = bin(body, Op::And)?;
        let (cm, cn, _) = call(codec)?;
        self.radix_codec_radix(cm, cn)?;
        Some((cm.into(), cn.into()))
    }
}
