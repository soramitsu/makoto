//! An alpha-normalized open expression with explicit outer arguments. Its
//! equality follows by replacing equal outer arguments at identical syntactic
//! positions. Bound terms never enter the solver's global equality classes.
use super::{Head, Id, Node, Terms};
use std::collections::BTreeMap;
use ukehi::term::{Bid, Bv, Pat, Spelling, Term};

fn variable(n: usize) -> Bv {
    Bv {
        id: 2 * n as u64,
        spelling: Spelling::Fixed(String::new()),
    }
}

struct Closure<'a> {
    terms: &'a mut Terms,
    locals: BTreeMap<Bid, Bv>,
    captures: Vec<Id>,
    steps: usize,
}
impl Closure<'_> {
    fn capture(&mut self, t: &Term, d: usize) -> Option<Term> {
        if self.captures.len() >= 128 {
            return None;
        }
        let id = self.terms.parse(t, d + 1)?;
        self.captures.push(id);
        Some(Term::Var(2 * self.captures.len() as u64 - 1))
    }
    fn body(&mut self, b: &Bv, t: &Term, d: usize) -> Option<(Bv, Term)> {
        let name = variable(self.locals.len());
        if self.locals.insert(b.id, name.clone()).is_some() {
            return None;
        }
        let body = self.form(t, d + 1)?;
        self.locals.remove(&b.id);
        Some((name, body))
    }
    fn form(&mut self, t: &Term, d: usize) -> Option<Term> {
        self.steps = self.steps.checked_sub(1)?;
        if d > 96 {
            return None;
        }
        // The local identities are fresh in regenerated terms. A binder-free
        // operand mentioning none of them is a value from the outer context.
        if independent(t, &self.locals, &mut 96) {
            return self.capture(t, d);
        }
        let mut child = |x: &Term| self.form(x, d + 1).map(Box::new);
        Some(match t {
            Term::Var(i) => self.locals.get(i)?.var(),
            Term::Forall(b, c, p) | Term::Exists(b, c, p) => {
                let (b, p) = self.body(b, p, d)?;
                if matches!(t, Term::Forall(..)) {
                    Term::Forall(b, c.clone(), Box::new(p))
                } else {
                    Term::Exists(b, c.clone(), Box::new(p))
                }
            }
            Term::Let(b, c, r, p) => {
                let r = child(r)?;
                let (b, p) = self.body(b, p, d)?;
                Term::Let(b, c.clone(), r, Box::new(p))
            }
            Term::Infix(op, a, b) => Term::Infix(*op, child(a)?, child(b)?),
            Term::Neg(x) => Term::Neg(child(x)?),
            Term::Not(x) => Term::Not(child(x)?),
            Term::BNot(x) => Term::BNot(child(x)?),
            Term::Ite(c, a, b) => Term::Ite(child(c)?, child(a)?, child(b)?),
            Term::CIte(k, c, a, b) => Term::CIte(k.clone(), child(c)?, child(a)?, child(b)?),
            Term::Proj(s, f) => Term::Proj(child(s)?, f.clone()),
            Term::StructUpdate(s, k, v) => Term::StructUpdate(child(s)?, k.clone(), child(v)?),
            Term::App(f, xs) => {
                let f = child(f)?;
                Term::App(
                    f,
                    xs.iter()
                        .map(|x| self.form(x, d + 1))
                        .collect::<Option<_>>()?,
                )
            }
            Term::ListLit(c, xs) => Term::ListLit(
                c.clone(),
                xs.iter()
                    .map(|x| self.form(x, d + 1))
                    .collect::<Option<_>>()?,
            ),
            Term::StructLit(c, fs) => Term::StructLit(
                c.clone(),
                fs.iter()
                    .map(|(k, x)| Some((k.clone(), self.form(x, d + 1)?)))
                    .collect::<Option<_>>()?,
            ),
            Term::Match(s, arms) => {
                let s = child(s)?;
                let mut out = Vec::new();
                for (p, v) in arms {
                    match p {
                        Pat::Some(Some(b)) => {
                            let (b, v) = self.body(b, v, d)?;
                            out.push((Pat::Some(Some(b)), v));
                        }
                        _ => out.push((p.clone(), self.form(v, d + 1)?)),
                    }
                }
                Term::Match(s, out)
            }
            _ => return None,
        })
    }
}

fn independent(t: &Term, locals: &BTreeMap<Bid, Bv>, left: &mut usize) -> bool {
    if *left == 0 {
        return false;
    }
    *left -= 1;
    let mut f = |x: &Term| independent(x, locals, left);
    match t {
        Term::Var(i) => !locals.contains_key(i),
        Term::Neg(x) | Term::BNot(x) | Term::Not(x) | Term::Proj(x, _) => f(x),
        Term::Infix(_, a, b) | Term::StructUpdate(a, _, b) => f(a) && f(b),
        Term::Ite(c, a, b) | Term::CIte(_, c, a, b) => f(c) && f(a) && f(b),
        Term::App(h, xs) => f(h) && xs.iter().all(f),
        Term::ListLit(_, xs) => xs.iter().all(f),
        Term::StructLit(_, fs) => fs.iter().all(|(_, v)| f(v)),
        Term::Forall(..)
        | Term::Exists(..)
        | Term::Let(..)
        | Term::Dite(..)
        | Term::CDite(..)
        | Term::Match(..)
        | Term::Hole => false,
        _ => true,
    }
}

pub(super) fn build(terms: &mut Terms, t: &Term, d: usize) -> Option<Node> {
    let mut c = Closure {
        terms,
        locals: BTreeMap::new(),
        captures: vec![],
        steps: 2048,
    };
    let body = c.form(t, d)?;
    Some(Node(Head::Closure(body), c.captures))
}

#[cfg(test)]
mod tests {
    use super::*;
    use ukehi::term::{eq, int, le, Bv, Carrier};
    use ukehi::{Goal, Hyp};
    #[test]
    fn alpha_equivalent_predicates_may_capture_equal_outer_arguments() {
        let x = Bv::new("x");
        let y = Bv::new("x");
        let a = Bv::new("a");
        let b = Bv::new("b");
        let forall = |x: &Bv, body: Term| Term::Forall(x.clone(), Carrier::Int, Box::new(body));
        let f = forall(&x, le(x.var(), a.var()));
        let mut g = Goal {
            binders: vec![],
            hyps: vec![
                Hyp {
                    term: eq(a.var(), b.var()),
                    origin: String::new(),
                },
                Hyp {
                    term: f,
                    origin: String::new(),
                },
            ],
            claim: forall(&y, le(y.var(), b.var())),
        };
        assert!(super::super::establish(&g));
        g.claim = forall(&y, le(b.var(), y.var()));
        assert!(!super::super::establish(&g));
        g.claim = forall(&y, eq(y.var(), int(0)));
        assert!(!super::super::establish(&g));
    }
}
