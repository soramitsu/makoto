//! Side-qualified public preservation rules. The two contracts share entry values by
//! position. Only mutable referents and the result get fresh values in the outcome.

#[path = "membership.rs"]
mod membership;
#[path = "transport.rs"]
mod transport;

use self::transport::Transport;
use crate::model::{Class, Goal, GoalBinder, Hyp};
use crate::names::{shape, R};
use crate::render::{carrier, is_bool, spec_fn_term, wf, Env, Rn};
use crate::symex::{Exec, Key, State, This};
use crate::term::*;
use makoto_base::Span;
use makoto_core::*;
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rule {
    Precondition,
    Outcome,
    EnsuresEquivalence,
    SpecDomain,
    SpecEquality,
    SpecResult,
    /// Auxiliary transport for reassignment to a local with an inferred private result type.
    ResultAssignment,
    TypeCorrespondence,
    SealedExample,
    Definedness,
    Refutation,
}

impl Rule {
    /// A counterexample to one of these rules is a public preservation failure.
    pub fn is_public_preservation(self) -> bool {
        matches!(self, Self::Precondition | Self::Outcome | Self::SpecDomain | Self::SpecEquality
            | Self::TypeCorrespondence | Self::SealedExample)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Side { Old, New }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Role { Entry(usize), Result, Final(usize), Base }

#[derive(Clone, Debug, PartialEq)]
pub struct Binder {
    /// Type ids index the comparison program.
    pub ty: Ty,
    pub side: Side,
    /// Indices refer to the formal parameter list.
    pub role: Role,
    /// Membership and (for mutable sequences) frame conditions of this source value.
    pub guards: Vec<Term>,
}

pub(super) enum Pair<'a> {
    Function(&'a Func, &'a Func),
    Lemma(&'a Lemma, &'a Lemma),
    Spec(&'a SpecFn, &'a SpecFn),
    Type(Ty, Ty),
    InferredResult(Ty, Ty),
    Example(&'a Example, &'a Func, &'a Func),
}

pub(super) struct Pending {
    pub rule: Rule,
    pub class: Class,
    pub binders: Vec<Binder>,
    pub goal: Goal,
    pub description: String,
}

#[derive(Clone, Default)]
struct Frame {
    vars: Vec<GoalBinder>,
    sources: Vec<Binder>,
    facts: Vec<Hyp>,
}

impl Frame {
    fn assume(&mut self, term: Term, origin: &str) {
        if !term.is_true() && !self.facts.iter().any(|h| h.term == term) {
            self.facts.push(Hyp { term, origin: origin.into() });
        }
    }

    fn bind(&mut self, p: &Program, ty: &Ty, side: Side, role: Role) -> R<Term> {
        let spelling = match role {
            Role::Entry(i) => format!("x{i}"),
            Role::Result => "r0".into(),
            Role::Final(i) => format!("y{i}"),
            Role::Base => "self0".into(),
        };
        let bv = Bv::new(spelling);
        let value = bv.var();
        let membership = wf(p, ty, &value, 0, Span::DUMMY)?;
        self.vars.push(GoalBinder {
            bv, carrier: carrier(p, ty, Span::DUMMY)?, source: format!("{side:?} {role:?}"),
        });
        self.sources.push(Binder {
            ty: ty.clone(), side, role,
            guards: if membership.is_true() { vec![] } else { vec![membership] },
        });
        Ok(value)
    }

    fn emit(&self, out: &mut Vec<Pending>, rule: Rule, class: Class, what: &str, claim: Term) {
        out.push(Pending {
            rule, class, description: what.into(), binders: self.sources.clone(),
            goal: Goal { binders: self.vars.clone(), hyps: self.facts.clone(), claim },
        });
    }
}

/// The same ordered conjunction can occur as an antecedent, or as split conclusions.
#[derive(Clone, Copy)]
enum Use { Assume, NarrowingDomain, Prove(Rule, Class) }

impl Use {
    fn establish(self, state: &mut Frame, out: &mut Vec<Pending>, what: &str, part: Term) {
        if let Self::Prove(rule, class) = self {
            state.emit(out, rule, class, what, part.clone());
        }
        state.assume(part, what);
    }
}

struct Contract<'a> {
    params: Vec<Param>,
    locals: &'a [LocalDecl],
    ret: &'a Ty,
    requires: &'a [Clause],
    ensures: &'a [Clause],
}

impl<'a> Contract<'a> {
    fn function(f: &'a Func) -> Self {
        Self { params: f.params.clone(), locals: &f.locals, ret: &f.ret,
            requires: &f.requires, ensures: &f.ensures }
    }

    fn logical(params: &[LocalId], locals: &'a [LocalDecl], ret: &'a Ty,
               requires: &'a [Clause], ensures: &'a [Clause]) -> Self {
        Self { params: params.iter().map(|l| Param { local: *l, mode: ParamMode::Value }).collect(),
            locals, ret, requires, ensures }
    }

    fn lemma(l: &'a Lemma) -> Self {
        Self::logical(&l.params, &l.locals, &Ty::Unit, &l.requires, &l.ensures)
    }

    fn spec(f: &'a SpecFn) -> Self {
        Self::logical(&f.params, &f.locals, &f.ret, &f.requires, &[])
    }

    fn ty(&self, i: usize) -> &Ty { &self.locals[self.params[i].local.index()].ty }

    fn env(&self, before: &[Term]) -> Env {
        let mut cur = vec![None; self.locals.len()];
        for (prm, v) in self.params.iter().zip(before) { cur[prm.local.index()] = Some(v.clone()); }
        Env { old: cur.clone(), cur, ..Env::default() }
    }
}

struct Entries {
    old_admissible: Frame,
    both_admissible: Frame,
    old: Env,
    new: Env,
}

struct Builder<'a> {
    transport: Transport<'a>,
    out: Vec<Pending>,
}

/// A clause's actual path-sensitive definedness conditions, obtained from the ordinary
/// executor. Close its internal pattern/quantifier variables. A comparison binder can then
/// always be decoded from a public value, even when a clause contains nested quantifiers.
fn definedness(p: &Program, locals: &[LocalDecl], env: &Env, e: &Spec) -> R<Vec<Term>> {
    let mut ex = Exec::new(p, locals, This::Other);
    ex.wd_top(&mut State::new(locals.len()), &mut env.clone(), e, Key::Decl)?;
    Ok(ex.drafts.into_iter().map(|d| {
        let mut t = imp_chain(d.goal.hyps.into_iter().map(|h| h.term).collect(), d.goal.claim);
        for b in d.goal.binders.into_iter().rev() {
            t = Term::Forall(b.bv, b.carrier, Box::new(t));
        }
        t
    }).collect())
}

impl Builder<'_> {
    fn check_slots(&self, old: &Contract<'_>, new: &Contract<'_>) -> R<()> {
        if old.params.len() != new.params.len() { return Err(shape(Span::DUMMY, "different arity")); }
        for (i, (a, b)) in old.params.iter().zip(&new.params).enumerate() {
            if a.mode != b.mode { return Err(shape(Span::DUMMY, "different parameter modes")); }
            self.transport.check(old.ty(i), new.ty(i))?;
        }
        self.transport.check(old.ret, new.ret)
    }

    fn wd(&mut self, frame: &mut Frame, locals: &[LocalDecl], env: &Env, e: &Spec,
          prefix: &[Term], rule: Rule, class: Class) -> R<()> {
        for guard in definedness(self.transport.p, locals, env, e)? {
            let guard = imp_chain(prefix.to_vec(), guard);
            frame.emit(&mut self.out, rule, class, "clause operand is defined", guard.clone());
            frame.assume(guard, "definedness of the clause operand");
        }
        Ok(())
    }

    fn clauses(&mut self, frame: &mut Frame, contract: &Contract<'_>, cs: &[Clause], env: &Env,
               use_: Use, name: &str, class: Class) -> R<()> {
        for (j, c) in cs.iter().enumerate() {
            self.wd(frame, contract.locals, env, &c.prop, &[], Rule::Definedness, class)?;
            let part = Rn::new(self.transport.p, env, false).prop(&c.prop)?;
            use_.establish(frame, &mut self.out, &format!("{name} {}", j + 1), part);
        }
        Ok(())
    }

    /// The conjunction including short-circuit definedness, without assuming its truth.
    /// In particular a negative example may already fail the very first guarantee.
    fn conjunction(&mut self, frame: &mut Frame, contract: &Contract<'_>, env: &Env,
                   guard_rule: Rule, class: Class) -> R<Term> {
        let mut terms = Vec::new();
        for c in contract.ensures {
            self.wd(frame, contract.locals, env, &c.prop, &terms, guard_rule, class)?;
            terms.push(Rn::new(self.transport.p, env, false).prop(&c.prop)?);
        }
        Ok(conj(terms))
    }

    fn type_definedness(&mut self, frame: &mut Frame, ty: &Ty, v: &Term, class: Class, rule: Rule) -> R<()> {
        let guard = membership::check(self.transport.p, ty, v, 0, membership::Check::Definedness)?;
        if !guard.is_true() {
            frame.emit(&mut self.out, rule, class, "membership predicates are defined", guard.clone());
            frame.assume(guard, "definedness of membership predicates");
        }
        Ok(())
    }

    fn membership(&mut self, frame: &mut Frame, ty: &Ty, v: &Term, what: &str, use_: Use, class: Class) -> R<()> {
        let guard_rule = if matches!(use_, Use::NarrowingDomain) { Rule::EnsuresEquivalence } else { Rule::Definedness };
        self.type_definedness(frame, ty, v, class, guard_rule)?;
        let w = wf(self.transport.p, ty, v, 0, Span::DUMMY)?;
        if !w.is_true() { use_.establish(frame, &mut self.out, what, w); }
        Ok(())
    }

    fn domain(&mut self, state: &mut Frame, c: &Contract<'_>, before: &[Term], env: &Env,
              use_: Use, class: Class, which: &str) -> R<()> {
        let n = self.out.len();
        for (i, v) in before.iter().enumerate() {
            self.membership(state, c.ty(i), v, &format!("{which} parameter {} is well-formed", i + 1), use_, class)?;
        }
        self.clauses(state, c, c.requires, env, use_, &format!("{which} requires"), class)?;
        if self.out.len() == n {
            if let Use::Prove(rule, class) = use_ {
                state.emit(&mut self.out, rule, class, &format!("{which} entry is admissible"), Term::True);
            }
        }
        Ok(())
    }

    fn entries(&mut self, a: &Contract<'_>, b: &Contract<'_>, class: Class, rule: Rule)
               -> R<Entries> {
        self.check_slots(a, b)?;
        let mut st = Frame::default();
        let mut old = Vec::new();
        let mut new = Vec::new();
        for i in 0..a.params.len() {
            let x = st.bind(self.transport.p, a.ty(i), Side::Old, Role::Entry(i))?;
            new.push(self.transport.value(a.ty(i), b.ty(i), x.clone())?);
            old.push(x);
        }
        let (ae, be) = (a.env(&old), b.env(&new));
        self.domain(&mut st, a, &old, &ae, Use::Assume, class, "OLD")?;
        let old_admissible = st.clone();
        self.domain(&mut st, b, &new, &be, Use::Prove(rule, class), class, "NEW")?;
        Ok(Entries { old_admissible, both_admissible: st, old: ae, new: be })
    }

    fn outcome_wf(&mut self, state: &mut Frame, c: &Contract<'_>, env: &Env,
                  use_: Use, which: &str, class: Class) -> R<()> {
        let r = env.result.as_ref().ok_or_else(|| shape(Span::DUMMY, "missing comparison result"))?;
        self.membership(state, c.ret, r, &format!("{which} result is well-formed"), use_, class)?;
        for (i, prm) in c.params.iter().enumerate().filter(|(_, p)| p.mode == ParamMode::RefMut) {
            let l = prm.local.index();
            let y = env.cur[l].as_ref().ok_or_else(|| shape(Span::DUMMY, "missing final referent"))?;
            let x = env.old[l].as_ref().ok_or_else(|| shape(Span::DUMMY, "missing initial referent"))?;
            self.membership(state, c.ty(i), y, &format!("{which} final referent {} is well-formed", i+1), use_, class)?;
            if matches!(c.ty(i), Ty::Array(..) | Ty::Slice(_)) {
                use_.establish(state, &mut self.out, &format!("{which} referent {} keeps its length", i+1),
                               eq(seq_len(y.clone()), seq_len(x.clone())));
            }
        }
        Ok(())
    }

    /// Open the outcome in the domain of the implication being checked, then
    /// explicitly transport it to the other world. Both worlds retain the same snapshot.
    fn outcomes(&self, st: &mut Frame, source: &Contract<'_>, target: &Contract<'_>,
                from: &mut Env, to: &mut Env, side: Side) -> R<()> {
        let y = st.bind(self.transport.p, source.ret, side, Role::Result)?;
        to.result = Some(self.transport.value(source.ret, target.ret, y.clone())?);
        from.result = Some(y);
        for (i, prm) in source.params.iter().enumerate().filter(|(_, p)| p.mode == ParamMode::RefMut) {
            let y = st.bind(self.transport.p, source.ty(i), side, Role::Final(i))?;
            if matches!(source.ty(i), Ty::Array(..) | Ty::Slice(_)) {
                let x = from.old[prm.local.index()].as_ref().expect("bound entry");
                st.sources.last_mut().expect("bound final").guards.push(eq(seq_len(y.clone()), seq_len(x.clone())));
            }
            to.cur[target.params[i].local.index()] = Some(self.transport.value(source.ty(i), target.ty(i), y.clone())?);
            from.cur[prm.local.index()] = Some(y);
        }
        Ok(())
    }

    fn callable(&mut self, a: Contract<'_>, b: Contract<'_>, executable: bool) -> R<()> {
        let entries = self.entries(&a, &b, Class::Precondition, Rule::Precondition)?;
        let (mut st, mut ae, mut be) = (entries.both_admissible, entries.old.clone(), entries.new.clone());
        self.outcomes(&mut st, &b, &a, &mut be, &mut ae, Side::New)?;
        let post = Class::Postcondition;
        self.outcome_wf(&mut st, &b, &be, Use::Assume, "NEW", post)?;
        self.clauses(&mut st, &b, b.ensures, &be, Use::Assume, "NEW ensures", post)?;
        let n = self.out.len();
        let prove = Use::Prove(Rule::Outcome, post);
        self.outcome_wf(&mut st, &a, &ae, prove, "OLD", post)?;
        self.clauses(&mut st, &a, a.ensures, &ae, prove, "OLD ensures", post)?;
        if n == self.out.len() {
            st.emit(&mut self.out, Rule::Outcome, post, "OLD admits the outcome", Term::True);
        }
        if executable {
            // A client's OLD example already supplied a typed OLD outcome at an
            // OLD-admissible entry. Neither NEW's requirements nor a strengthened NEW
            // result refinement may exclude a counterexample to ensures equivalence.
            let (mut equiv, mut ae, mut be) = (entries.old_admissible, entries.old, entries.new);
            self.outcomes(&mut equiv, &a, &b, &mut ae, &mut be, Side::Old)?;
            self.outcome_wf(&mut equiv, &a, &ae, Use::NarrowingDomain, "OLD", post)?;
            let ea = self.conjunction(&mut equiv, &a, &ae, Rule::EnsuresEquivalence, post)?;
            let eb = self.conjunction(&mut equiv, &b, &be, Rule::EnsuresEquivalence, post)?;
            equiv.emit(&mut self.out, Rule::EnsuresEquivalence, post,
                       "ensures conjunctions agree on OLD-admissible entries", infix(Op::Iff, ea, eb));
        }
        Ok(())
    }

    fn spec(&mut self, old: &SpecFn, new: &SpecFn) -> R<()> {
        let (a, b) = (Contract::spec(old), Contract::spec(new));
        let class = Class::SpecWf;
        let entries = self.entries(&a, &b, class, Rule::SpecDomain)?;
        let (mut st, ae, be) = (entries.both_admissible, entries.old, entries.new);
        let call = |f: &SpecFn, env: &Env| -> R<Term> {
            let args = f.params.iter().map(|id| env.cur[id.index()].clone().expect("bound parameter")).collect();
            Ok(app(spec_fn_term(f, f.span)?, args))
        };
        let (x, y) = (call(old, &ae)?, call(new, &be)?);
        // The retained calls are interpreted by the two independently emitted definitions.
        // For Boolean definitions the actual emitted result is Prop.
        let same = if is_bool(self.transport.p, &old.ret) {
            infix(Op::Iff, x.clone(), y.clone())
        } else {
            eq(x.clone(), self.transport.value(&new.ret, &old.ret, y.clone())?)
        };
        for (f, mut value) in [(old, x), (new, y)] {
            if is_bool(self.transport.p, &f.ret) { value = app1("Makoto.toBool", value); }
            self.type_definedness(&mut st, &f.ret, &value, class, Rule::Definedness)?;
            let w = wf(self.transport.p, &f.ret, &value, 0, f.span)?;
            if !w.is_true() {
                st.emit(&mut self.out, Rule::SpecResult, class, "specification result is well-formed", w);
            }
        }
        st.emit(&mut self.out, Rule::SpecEquality, class, "unfolded specification results agree", same);
        Ok(())
    }

    fn example(&mut self, x: &Example, a: Contract<'_>, b: Contract<'_>) -> R<()> {
        self.check_slots(&a, &b)?;
        if x.args.len() != b.params.len() { return Err(shape(x.span, "example arity mismatch")); }
        let class = Class::Example;
        let prove = Use::Prove(Rule::SealedExample, class);
        let mut st = Frame::default();
        let closed = Env::default();
        let mut args = Vec::new();
        let mut finals = Vec::new();
        for (i, arg) in x.args.iter().enumerate() {
            self.wd(&mut st, &[], &closed, &arg.before, &[], Rule::Definedness, class)?;
            let before = Rn::new(self.transport.p, &closed, false).data(&arg.before)?;
            args.push(self.transport.value(a.ty(i), b.ty(i), before)?);
            if let Some(v) = &arg.after {
                self.wd(&mut st, &[], &closed, v, &[], Rule::Definedness, class)?;
                let after = Rn::new(self.transport.p, &closed, false).data(v)?;
                finals.push((b.params[i].local, self.transport.value(a.ty(i), b.ty(i), after)?));
            }
        }
        let mut env = b.env(&args);
        let r = match &x.outcome {
            None => Term::Unit,
            Some(s) => {
                self.wd(&mut st, &[], &closed, s, &[], Rule::Definedness, class)?;
                Rn::new(self.transport.p, &closed, false).data(s)?
            }
        };
        let pre = env.clone();
        for (i, v) in args.iter().enumerate() {
            self.membership(&mut st, b.ty(i), v, &format!("NEW parameter {} is well-formed", i+1), prove, class)?;
        }
        env.result = Some(self.transport.value(a.ret, b.ret, r)?);
        for (id, value) in finals { env.cur[id.index()] = Some(value); }
        self.outcome_wf(&mut st, &b, &env, prove, "NEW", class)?;
        self.clauses(&mut st, &b, b.requires, &pre, prove, "NEW requires", class)?;
        let all = self.conjunction(&mut st, &b, &env, Rule::Definedness, class)?;
        let (what, claim) = if x.positive { ("NEW admits OLD observation", all) }
                            else { ("NEW forbids OLD observation", not(all)) };
        st.emit(&mut self.out, Rule::SealedExample, class, what, claim);
        Ok(())
    }

    fn correspond(&mut self, old: Ty, new: Ty, rule: Rule) -> R<()> {
        self.transport.check(&old, &new)?;
        let p = self.transport.p;
        let mut frame = Frame::default();
        let x = frame.bind(p, old.base(p), Side::Old, Role::Base)?;
        let w = membership::check(p, &old, &x, 0, membership::Check::Base)?;
        frame.sources[0].guards.clear();
        if !w.is_true() { frame.sources[0].guards.push(w.clone()); }
        frame.assume(w, "well-formed common base");
        let y = self.transport.value(&old, &new, x.clone())?;
        self.type_definedness(&mut frame, &old, &x, Class::Refinement, Rule::Definedness)?;
        self.type_definedness(&mut frame, &new, &y, Class::Refinement, Rule::Definedness)?;
        let a = wf(p, &old, &x, 0, Span::DUMMY)?;
        let b = wf(p, &new, &y, 0, Span::DUMMY)?;
        let (op, description) = if rule == Rule::ResultAssignment {
            (Op::Imp, "assignment to an inferred OLD result remains well-formed")
        } else {
            (Op::Iff, "OLD and NEW membership agree")
        };
        frame.emit(&mut self.out, rule, Class::Refinement, description, infix(op, a, b));
        Ok(())
    }
}

pub(super) fn generate(p: &Program, pair: Pair<'_>, names: &BTreeMap<String, (String, String)>)
                       -> Result<Vec<Pending>, String> {
    let mut b = Builder { transport: Transport { p, names }, out: Vec::new() };
    match pair {
        Pair::Function(x,y) => b.callable(Contract::function(x), Contract::function(y), true),
        Pair::Lemma(x,y) => b.callable(Contract::lemma(x), Contract::lemma(y), false),
        Pair::Spec(x,y) => b.spec(x,y),
        Pair::Type(x,y) => b.correspond(x,y,Rule::TypeCorrespondence),
        Pair::InferredResult(x,y) => b.correspond(x,y,Rule::ResultAssignment),
        Pair::Example(e,x,y) => b.example(e, Contract::function(x), Contract::function(y)),
    }.map_err(|d| d.message)?;
    Ok(b.out)
}

#[cfg(test)]
#[path = "goals_tests.rs"]
mod tests;
