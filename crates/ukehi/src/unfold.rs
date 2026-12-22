//! Bounded definitional unfolding for the native arithmetic profile. Both the
//! input goals and the definitions come from Ukehi's checked Core translation.
//! Nothing about a definition is supplied by evidence or proof scripts.
mod fold_step;
mod structural;

use crate::defs::definition;
use crate::model::{Goal, Hyp};
use crate::term::{Bid, Bv, Pat, Term};
use makoto_base::Diagnostic;
use makoto_core::Program;
use std::collections::{BTreeMap,BTreeSet};

// Keep individual definitions small and bound every copied node, including
// repeated parameter uses, across one complete goal.
const MAX_BODY_NODES: usize = 128;
const MAX_BODY_DEPTH: usize = 32;
const MAX_UNFOLDS_DEEP: usize = 12;
const MAX_DEPTH: usize = 256;
const MAX_GOAL_NODES: usize = 65_536;
const LIMIT: &str = "native proof limit: specification unfolding";
type Result<T> = std::result::Result<T, String>;

#[derive(Clone, Debug)]
struct Body {
    params: Vec<Bid>,
    term: Term,
}

#[derive(Clone, Debug, Default)]
pub struct DefinitionBodies {
    structural: Vec<structural::Rule>,
    pub(crate) ground: crate::ground::Bodies,
    big_examples: crate::ground::BigExamples,
    pub(crate) induction: crate::equations::induction::Properties,
    datatypes: crate::Datatypes,
    sums: crate::GuardedSums,
    countdowns: crate::Countdowns,
    modules: BTreeMap<String, BTreeMap<String, Body>>,
}

impl DefinitionBodies {
    /// Select small nonrecursive definitions from the typed emission tree.
    /// Each application freshens quantifier and pattern binders before substitution.
    pub fn from_program(p: &Program) -> std::result::Result<Self, Diagnostic> {
        crate::defs::spec_order(p)?;
        let mut table = Self {
            datatypes: crate::Datatypes::from_program(p)?,
            sums: crate::GuardedSums::from_program(p)?,
            countdowns: crate::Countdowns::from_program(p)?,
            big_examples: crate::ground::BigExamples::from_program(p)?,
            ..Self::default()
        };
        for f in &p.spec_fns {
            if f.recursive && table.recursive_refusal(&f.name.module, &f.name.name).is_some() {
                continue;
            }
            let def = definition(p, f)?;
            table.induction.insert(p, f)?;
            table.ground.insert(&f.name.module, &f.name.name, &def);
            if f.recursive || def.params.len() > 32 {
                continue;
            }
            let params: Vec<_> = def.params.iter().map(|(b, _, _)| b.id).collect();
            let mut budget = MAX_BODY_NODES;
            if eligible(&def.body, &params, 0, &mut budget) {
                table
                    .modules
                    .entry(f.name.module.clone())
                    .or_default()
                    .insert(
                        f.name.name.clone(),
                        Body {
                            params,
                            term: def.body,
                        },
                    );
            }
        }
        // A call can cross a module boundary to a later declaration.
        // Inspect domain guards only after all equations are available.
        if p.spec_fns.iter().any(|f| matches!(f.ret, makoto_core::Ty::MathMap(..))) {
            for f in &p.spec_fns {
                table.add_structural(p, f);
            }
        }
        Ok(table)
    }

    /// The caller supplies a recursive declaration from this same program.
    /// An admitted declaration may supply its guarded canonical equations and
    /// independently discharged induction steps to the native verifier.
    pub fn recursive_refusal(&self, module: &str, name: &str) -> Option<&str> {
        if self.sums.contains(module, name) || self.countdowns.contains(module, name) {
            None
        } else {
            Some(
                self.countdowns
                    .blocked_reason(module, name)
                    .unwrap_or("recursive declaration is outside the admitted schemas"),
            )
        }
    }

    pub(crate) fn declaration_body(&self, module: &str, name: &str) -> Option<&crate::ground::Body> {
        self.ground.get(module, name)
    }

    /// Borrow an admitted declaration for closed evaluation. The body includes
    /// the emitted domain guard and both off-domain and conditional defaults.
    /// Refused recursive declarations have no equation in this table.
    pub fn admitted_equation(
        &self,
        module: &str,
        name: &str,
    ) -> Option<(&[(Bid, crate::term::Carrier)], &crate::term::Carrier, &Term)> {
        let body = self.declaration_body(module, name)?;
        Some((&body.params, &body.result, &body.term))
    }

    pub(crate) fn recursive_body(&self, module: &str, name: &str) -> Option<&crate::ground::Body> {
        self.recursive_refusal(module, name).is_none().then(|| self.ground.get(module, name)).flatten()
    }

    /// Return the actual, capture-avoiding right hand side of this observed
    /// call. Only already admitted declarations have an entry in the table.
    pub fn observed_body(&self,call:&Term,outer:&BTreeSet<Bid>)->Option<Term>{
        let Term::App(head,args)=call else{return None;};
        let Term::SpecFn{module,name}=head.as_ref() else{return None;};
        crate::equations::applied_body(self.declaration_body(module,name)?,args.clone(),outer)
    }

    /// Exact one-step equation for an admitted integer-valued declaration.
    /// The copied body includes the definition's original domain check.
    pub fn integer_equation(&self,m:&str,n:&str,args:Vec<Term>,outer:&BTreeSet<Bid>)->Option<Term>{
        let body=self.declaration_body(m,n)?;
        if body.result!=crate::term::Carrier::Int || body.params.iter().any(|(_,c)|*c!=crate::term::Carrier::Int){return None;}
        crate::equations::applied_body(body,args,outer)
    }

    /// Inclusive bounds for the exact admitted integer declaration on every
    /// tuple in the supplied box. Includes off-domain default values.
    pub fn integer_image(&self,module:&str,name:&str,args:Vec<(i128,i128)>)->Option<(i128,i128)>{
        self.ground.integer_image(module,name,args)
    }

    pub fn datatypes(&self) -> &crate::Datatypes {
        &self.datatypes
    }

    /// Compute closed subterms from admitted, canonically regenerated definitions.
    pub fn evaluate_context(&self,goal:&mut Goal)->bool {
        self.ground.evaluate_context(goal,&self.datatypes)
    }

    /// Recover concrete option payloads through the admitted encoding and
    /// strictly positive match contracts in this regenerated sequent.
    pub fn evaluate_encodings(&self, goal: &mut Goal) -> bool {
        crate::ground::context::reduce_encodings(self, &self.ground, goal, &self.datatypes)
    }

    pub fn compute(&self, goal: &mut Goal) {
        self.big_examples.fold(goal);
        self.ground.reduce(goal, &self.datatypes);
    }

    pub fn guarded_sums(&self) -> &crate::GuardedSums {
        &self.sums
    }

    /// Instantiate just the outermost call. Nested specification functions keep
    /// their exact names and arguments so a checker can use their congruence.
    pub fn unfold_head(&self, t: &Term) -> Result<Option<Term>> {
        let Term::App(head, actuals) = t else {
            return Ok(None);
        };
        let Term::SpecFn { module, name } = head.as_ref() else {
            return Ok(None);
        };
        let Some(body) = self.modules.get(module).and_then(|m| m.get(name)) else {
            return Ok(None);
        };
        if body.params.len() != actuals.len() {
            return Err("invalid specification function arity".into());
        }
        let bound = body.params.iter().copied().zip(actuals).collect();
        let mut expander = Expander {
            table: self,
            remaining: MAX_GOAL_NODES,
            look_up_calls: false,
        };
        expander.visit(&body.term, &bound, 0, 1, true).map(Some)
    }

    /// Replace eligible calls with their exact emitted bodies. Every other call
    /// remains in the goal; the downstream checker must handle it or report it
    /// unsupported. Resource exhaustion fails the transformation.
    pub fn unfold(&self, goal: &Goal) -> Result<Goal> {
        if goal.binders.len() > 4096 || goal.hyps.len() > 128 {
            return Err("native proof limit: binder declarations or hypotheses".into());
        }
        let mut expander = Expander {
            table: self,
            remaining: MAX_GOAL_NODES,
            look_up_calls: true,
        };
        let mut hyps = Vec::new();
        let empty = BTreeMap::new();
        for hyp in &goal.hyps {
            let term = expander.visit(&hyp.term, &empty, 0, 0, true)?;
            hyps.push(Hyp {
                term,
                origin: hyp.origin.clone(),
            });
        }
        let claim = expander.visit(&goal.claim, &empty, 0, 0, true)?;
        Ok(Goal {
            binders: goal.binders.clone(),
            hyps,
            claim,
        })
    }
}

fn eligible(term: &Term, params: &[Bid], depth: usize, remaining: &mut usize) -> bool {
    if *remaining == 0 || depth > MAX_BODY_DEPTH {
        return false;
    }
    *remaining -= 1;
    let mut child = |t: &Term| eligible(t, params, depth + 1, remaining);
    match term {
        Term::Var(id) => params.contains(id),
        Term::Int(_)
        | Term::Nat(_)
        | Term::True
        | Term::False
        | Term::BTrue
        | Term::BFalse
        | Term::Const(_)
        | Term::SpecFn { .. } => true,
        Term::Ctor { .. } | Term::NoneLit(_) | Term::Unit => true,
        Term::Neg(a) | Term::BNot(a) | Term::Not(a) | Term::Proj(a, _) => child(a),
        Term::Infix(_, a, b) => child(a) && child(b),
        Term::Ite(c, a, b) | Term::CIte(_, c, a, b) => child(c) && child(a) && child(b),
        // Only the typed empty literals carry explicit type arguments.
        Term::App(f, args) => match (f.as_ref(), args.as_slice()) {
            (Term::Const("@Makoto.V2.Map.empty"), [Term::Type(_), Term::Type(_)])
            | (Term::Const("@Makoto.V2.Set.empty"), [Term::Type(_)]) => true,
            _ => child(f) && args.iter().all(child),
        },
        Term::ListLit(_, values) => values.iter().all(child),
        Term::StructLit(_, fields) => fields.iter().all(|(_, x)| child(x)),
        Term::StructUpdate(s, _, v) => child(s) && child(v),
        Term::Match(s, arms) => {
            if !child(s) {
                return false;
            }
            arms.iter().all(|(pat, body)| {
                let mut scoped = params.to_vec();
                if let Pat::Some(Some(b)) = pat {
                    if scoped.contains(&b.id) {
                        return false;
                    }
                    scoped.push(b.id);
                }
                eligible(body, &scoped, depth + 1, remaining)
            })
        }
        Term::Let(b, _, value, body) if !params.contains(&b.id) => {
            if !child(value) {
                return false;
            }
            let mut scoped = params.to_vec();
            scoped.push(b.id);
            eligible(body, &scoped, depth + 1, remaining)
        }
        Term::Forall(b, _, body) | Term::Exists(b, _, body) if !params.contains(&b.id) => {
            let mut scoped = params.to_vec();
            scoped.push(b.id);
            eligible(body, &scoped, depth + 1, remaining)
        }
        _ => false,
    }
}

struct Expander<'a> {
    table: &'a DefinitionBodies,
    remaining: usize,
    look_up_calls: bool,
}

impl Expander<'_> {
    fn visit(
        &mut self,
        term: &Term,
        args: &BTreeMap<Bid, &Term>,
        depth: usize,
        calls: usize,
        expand: bool,
    ) -> Result<Term> {
        if self.remaining == 0 || depth > MAX_DEPTH {
            return Err(LIMIT.into());
        }
        self.remaining -= 1;
        let next = depth + 1;
        if let Term::Var(id) = term {
            if let Some(value) = args.get(id) {
                // The argument has already been instantiated in the caller's
                // scope. Copy it without either re-expansion or substitution.
                return self.visit(value, &BTreeMap::new(), next, calls, false);
            }
        }
        if let Term::App(f, actuals) = term {
            if expand && self.look_up_calls {
                if let Term::SpecFn { module, name } = f.as_ref() {
                    if let Some(body) = self.table.modules.get(module).and_then(|m| m.get(name)) {
                        if actuals.len() != body.params.len() {
                            return Err("invalid specification function arity".into());
                        }
                        if calls >= MAX_UNFOLDS_DEEP {
                            return Err(LIMIT.into());
                        }
                        let values = actuals
                            .iter()
                            .map(|a| self.visit(a, args, next, calls, true))
                            .collect::<Result<Vec<_>>>()?;
                        let bound = body.params.iter().copied().zip(&values).collect();
                        return self.visit(&body.term, &bound, next, calls + 1, true);
                    }
                }
            }
        }
        if calls > 0 && expand {
            if let Term::Let(b, _, value, body) = term {
                let value = self.visit(value, args, next, calls, true)?;
                let mut scoped = args.clone();
                scoped.insert(b.id, &value);
                return self.visit(body, &scoped, next, calls, true);
            }
            if let Term::Forall(b, c, body) | Term::Exists(b, c, body) = term {
                let fresh = Bv::new(b.spelling());
                let var = fresh.var();
                let mut scoped = args.clone();
                scoped.insert(b.id, &var);
                let body = Box::new(self.visit(body, &scoped, next, calls, true)?);
                return Ok(if matches!(term, Term::Forall(..)) {
                    Term::Forall(fresh, c.clone(), body)
                } else {
                    Term::Exists(fresh, c.clone(), body)
                });
            }
            if let Term::Match(subject, arms) = term {
                let subject = Box::new(self.visit(subject, args, next, calls, true)?);
                let mut fresh_arms = Vec::with_capacity(arms.len());
                for (pat, body) in arms {
                    if let Pat::Some(Some(b)) = pat {
                        let fresh = Bv::new(b.spelling());
                        let var = fresh.var();
                        let mut scoped = args.clone();
                        scoped.insert(b.id, &var);
                        fresh_arms.push((
                            Pat::Some(Some(fresh)),
                            self.visit(body, &scoped, next, calls, true)?,
                        ));
                    } else {
                        fresh_arms.push((pat.clone(), self.visit(body, args, next, calls, true)?));
                    }
                }
                return Ok(Term::Match(subject, fresh_arms));
            }
        }
        let mut child = |t: &Term| self.visit(t, args, next, calls, expand);
        Ok(match term {
            Term::App(f, ts) => Term::App(
                Box::new(child(f)?),
                ts.iter().map(child).collect::<Result<_>>()?,
            ),
            Term::Infix(op, a, b) => Term::Infix(*op, Box::new(child(a)?), Box::new(child(b)?)),
            Term::Not(a) => Term::Not(Box::new(child(a)?)),
            Term::BNot(a) => Term::BNot(Box::new(child(a)?)),
            Term::Neg(a) => Term::Neg(Box::new(child(a)?)),
            Term::Forall(b, c, t) => Term::Forall(b.clone(), c.clone(), Box::new(child(t)?)),
            Term::Exists(b, c, t) => Term::Exists(b.clone(), c.clone(), Box::new(child(t)?)),
            Term::Let(b, c, v, t) => Term::Let(
                b.clone(),
                c.clone(),
                Box::new(child(v)?),
                Box::new(child(t)?),
            ),
            Term::Ite(c, a, b) => Term::Ite(
                Box::new(child(c)?),
                Box::new(child(a)?),
                Box::new(child(b)?),
            ),
            Term::Dite(v, c, a, b) => Term::Dite(
                v.clone(),
                Box::new(child(c)?),
                Box::new(child(a)?),
                Box::new(child(b)?),
            ),
            Term::CIte(k, c, a, b) => Term::CIte(
                k.clone(),
                Box::new(child(c)?),
                Box::new(child(a)?),
                Box::new(child(b)?),
            ),
            Term::CDite(k, v, c, a, b) => Term::CDite(
                k.clone(),
                v.clone(),
                Box::new(child(c)?),
                Box::new(child(a)?),
                Box::new(child(b)?),
            ),
            Term::Match(s, arms) => Term::Match(
                Box::new(child(s)?),
                arms.iter()
                    .map(|(p, t)| Ok((p.clone(), child(t)?)))
                    .collect::<Result<_>>()?,
            ),
            Term::Proj(s, k) => Term::Proj(Box::new(child(s)?), k.clone()),
            Term::StructLit(c, fs) => Term::StructLit(
                c.clone(),
                fs.iter()
                    .map(|(k, t)| Ok((k.clone(), child(t)?)))
                    .collect::<Result<_>>()?,
            ),
            Term::StructUpdate(s, k, t) => {
                Term::StructUpdate(Box::new(child(s)?), k.clone(), Box::new(child(t)?))
            }
            Term::ListLit(c, ts) => {
                Term::ListLit(c.clone(), ts.iter().map(child).collect::<Result<_>>()?)
            }
            Term::Var(_)
            | Term::Const(_)
            | Term::Hole
            | Term::Ctor { .. }
            | Term::SpecFn { .. }
            | Term::Int(_)
            | Term::Nat(_)
            | Term::True
            | Term::False
            | Term::BTrue
            | Term::BFalse
            | Term::Unit
            | Term::Type(_)
            | Term::NoneLit(_) => term.clone(),
        })
    }
}
