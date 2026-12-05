//! A fold that recurses from the exclusive end toward a fixed start only
//! observes cells in [start,end). Check this on the emitted definition.
use super::{args, element_range};
use crate::term::{infix, int, Bid, Carrier, Op, Term};
use crate::DefinitionBodies;
use std::collections::BTreeSet;

#[derive(Debug)]
pub struct FoldFootprint {
    pub list: usize,
    pub start: usize,
    pub end: usize,
    pub element_ranges: BTreeSet<(i128, i128)>,
    pub shifted: bool,
}
struct Check<'a> {
    head: Term,
    params: &'a [(Bid, Carrier)],
    list: Term,
    first: Term,
    end: Term,
    remaining: usize,
    ranges: BTreeSet<(i128, i128)>,
    recursed: bool,
}
impl Check<'_> {
    fn same(&mut self, t: &Term, step: bool, depth: usize) -> bool {
        if depth > 64 || self.remaining == 0 {
            return false;
        }
        self.remaining -= 1;
        let d = depth + 1;
        match t {
            Term::Var(i) => *t != self.list && self.params.iter().any(|(b, _)| b == i),
            Term::Int(_)
            | Term::Nat(_)
            | Term::True
            | Term::False
            | Term::BTrue
            | Term::BFalse
            | Term::Const(_)
            | Term::Ctor { .. }
            | Term::Unit => true,
            Term::Infix(_, a, b) => self.same(a, step, d) && self.same(b, step, d),
            Term::Neg(x) | Term::Not(x) | Term::BNot(x) => self.same(x, step, d),
            Term::Forall(i, _, _) => {
                if self.params.iter().any(|(b, _)| *b == i.id) {
                    return false;
                }
                let Some((s, lo, hi)) = element_range(t) else {
                    return false;
                };
                if s != &self.list {
                    return false;
                }
                self.ranges.insert((lo, hi));
                self.ranges.len() <= 4
            }
            Term::App(f, xs) if f.as_ref() == &self.head => {
                let mut smaller = self
                    .params
                    .iter()
                    .map(|(id, _)| Term::Var(*id))
                    .collect::<Vec<_>>();
                *smaller.last_mut().unwrap() = infix(Op::Sub, self.end.clone(), int(1));
                if !step || xs != &smaller {
                    return false;
                }
                self.recursed = true;
                true
            }
            Term::App(f, xs) => {
                if args(t, "Makoto.Seq.len") == Some(std::slice::from_ref(&self.list)) {
                    return true;
                }
                if let Some([s, i]) = args(t, "Makoto.Seq.get") {
                    if s == &self.list {
                        return step && *i == infix(Op::Sub, self.end.clone(), int(1));
                    }
                }
                matches!(f.as_ref(), Term::Const(_) | Term::SpecFn { .. })
                    && xs.iter().all(|p| self.same(p, step, d))
            }
            Term::Ite(test, yes, no)
            | Term::CIte(_, test, yes, no)
            | Term::Dite(_, test, yes, no)
            | Term::CDite(_, _, test, yes, no) => {
                if let Term::Dite(b, ..) | Term::CDite(_, b, ..) = t {
                    if self.params.iter().any(|(i, _)| *i == b.id) {
                        return false;
                    }
                }
                let at_start = matches!(test.as_ref(),Term::Infix(Op::Eq,x,y)
                    if (x.as_ref()==&self.end && y.as_ref()==&self.first) ||
                       (y.as_ref()==&self.end && x.as_ref()==&self.first));
                self.same(test, step, d)
                    && self.same(yes, step && !at_start, d)
                    && self.same(no, step || at_start, d)
            }
            _ => false,
        }
    }
}
impl DefinitionBodies {
    /// For equal-length lists satisfying the returned element ranges, equal
    /// other arguments and 0 <= start <= end <= len, equality of all reads
    /// on [start,end) suffices for equal results, by induction on end-start.
    pub fn fold_footprint(&self, module: &str, name: &str) -> Option<FoldFootprint> {
        let body = self.recursive_body(module, name)?;
        let list = match body.params.as_slice() {
            [(_, Carrier::List(c)), (_, Carrier::Int), (_, Carrier::Int)]
                if **c == Carrier::Int =>
            {
                0
            }
            [(_, Carrier::Int), (_, Carrier::List(c)), (_, Carrier::Int), (_, Carrier::Int)]
                if **c == Carrier::Int =>
            {
                1
            }
            _ => return None,
        };
        if body.result != Carrier::Int {
            return None;
        }
        let start = list + 1;
        let end = list + 2;
        let mut pass = Check {
            head: Term::SpecFn {
                module: module.into(),
                name: name.into(),
            },
            params: &body.params,
            list: Term::Var(body.params[list].0),
            first: Term::Var(body.params[start].0),
            end: Term::Var(body.params[end].0),
            remaining: 768,
            ranges: BTreeSet::new(),
            recursed: false,
        };
        if !pass.same(&body.term, false, 0) || !pass.recursed {
            return None;
        }
        Some(FoldFootprint {
            list,
            start,
            end,
            shifted: shifted(body, &pass.head, &pass.list, &pass.first, &pass.end),
            element_ranges: pass.ranges,
        })
    }
}

impl DefinitionBodies {
    /// A predicate with scalar length bounds and a uniform required value
    /// throughout a literal-start, argument-end interval.
    pub fn uniform_read_window(&self, module: &str, name: &str) -> Option<i128> {
        let body = self.declaration_body(module, name)?;
        let [(list, Carrier::List(c)), (end, Carrier::Int)] = body.params.as_slice() else {
            return None;
        };
        if **c != Carrier::Int || body.result != Carrier::Prop {
            return None;
        }
        let list = Term::Var(*list);
        let end = Term::Var(*end);
        let Term::Infix(Op::And, limits, all) = &body.term else {
            return None;
        };
        let Term::Forall(j, Carrier::Int, p) = all.as_ref() else {
            return None;
        };
        if j.var() == list || j.var() == end {
            return None;
        }
        let Term::Infix(Op::Imp, domain, eq) = p.as_ref() else {
            return None;
        };
        let Term::Infix(Op::And, lower, upper) = domain.as_ref() else {
            return None;
        };
        let (start, i) = super::bin(lower, Op::Le)?;
        let first = super::integer(start)?;
        if i != &j.var() || **upper != infix(Op::Lt, j.var(), end.clone()) {
            return None;
        }
        let (read, value) = super::bin(eq, Op::Eq)?;
        if args(read, "Makoto.Seq.get")? != [list.clone(), j.var()]
            || super::integer(value).is_none()
        {
            return None;
        }
        let (lo, hi) = super::bin(limits, Op::And)?;
        (lo == &infix(Op::Le, int(first), end.clone())
            && hi == &infix(Op::Le, end, crate::term::seq_len(list)))
            .then_some(first)
    }
}

/// The cross-offset law is stricter: within the established full domains
/// neither the initial result nor the step may depend on an absolute position.
fn shifted(body: &crate::ground::Body, head: &Term, list: &Term, start: &Term, end: &Term) -> bool {
    fn arms(t: &Term) -> Option<(&Term, &Term, &Term)> {
        match t {
            Term::Ite(c, a, b)
            | Term::CIte(_, c, a, b)
            | Term::Dite(_, c, a, b)
            | Term::CDite(_, _, c, a, b) => Some((c, a, b)),
            _ => None,
        }
    }
    let Some((domain, inner, _)) = arms(&body.term) else {
        return false;
    };
    let Some((base, zero, step)) = arms(inner) else {
        return false;
    };
    if body.params.len() != 3
        || base != &infix(Op::Eq, end.clone(), start.clone())
        || !matches!(zero, Term::Int(_))
    {
        return false;
    }
    let mut terms = vec![domain];
    while let Some(t) = terms.pop() {
        if let Term::Infix(Op::And, a, b) = t {
            terms.push(a);
            terms.push(b);
        } else if !matches!(element_range(t),Some((s,_,_)) if s==list)
            && t != &crate::term::le(int(0), start.clone())
            && t != &crate::term::le(start.clone(), end.clone())
            && t != &crate::term::le(end.clone(), crate::term::seq_len(list.clone()))
        {
            return false;
        }
    }
    let Term::App(f, xs) = step else {
        return false;
    };
    let last = infix(Op::Sub, end.clone(), int(1));
    let prior = crate::term::app(
        head.clone(),
        vec![list.clone(), start.clone(), last.clone()],
    );
    let read = crate::term::seq_get(list.clone(), last);
    // No untracked dependence on the list, start, end, proof arguments or
    // local binders is possible in an application of this exact form.
    matches!(f.as_ref(), Term::SpecFn { .. })
        && f.as_ref() != head
        && xs.as_slice() == [prior, read]
}
