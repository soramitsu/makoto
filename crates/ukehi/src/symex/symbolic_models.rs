//! Specialize a checked pure definition at the symbolic *entry* of a call.
//! Use the existing Core rules for arithmetic, joins, loop cuts, loans and
//! nested calls. Keep every returning path, with the result and all final
//! referents in the same disjunct. No proof script or target claim is read.
use super::*;

const MAX_DEPTH: usize = 8;
const MAX_STATEMENTS: usize = 256;
const MAX_RETURNS: usize = 16;
const MAX_OBSERVATIONS: usize = 16;
const MAX_NODES: usize = 8192;
const MAX_PARAMS: usize = 64;

struct ReturnPath {
    binders: Vec<GoalBinder>,
    facts: Vec<Term>,
    outputs: Vec<Term>,
}

#[derive(Clone)]
pub(super) struct Observation {
    id: FnId,
    inputs: Vec<Term>,
    outputs: Vec<Term>,
}

/// Each function's ordinary execution owns one budget. A nested execution
/// borrows the remaining budget, including across sibling branches.
pub(super) struct Expansion {
    stack: Vec<FnId>,
    remaining: usize,
    nodes: usize,
    // Congruence is independent of expansion. Even an oversized first
    // call must leave room to compare a later call to the same model.
    observation_nodes: usize,
    returns: Vec<ReturnPath>,
}

impl Exec<'_> {
    pub(crate) fn enable_models(&mut self) {
        self.models = Some(Box::new(Expansion {
            stack: vec![],
            remaining: MAX_STATEMENTS,
            nodes: MAX_NODES,
            observation_nodes: MAX_NODES,
            returns: vec![],
        }));
    }

    pub(super) fn in_model(&self) -> bool {
        self.models.as_ref().is_some_and(|m| !m.stack.is_empty())
    }

    pub(super) fn apply_model(
        &mut self,
        st: &mut State,
        id: FnId,
        snap: &[Option<Term>],
        result: Option<&Bv>,
        writes: &[Bv],
    ) {
        let f = self.p.func(id);
        let Some(model) = self.models.as_mut() else {
            return;
        };
        let root = model.stack.is_empty();
        // At the boundary only a validated pin authorizes expansion. Inside
        // it, the pin covers even the unannotated helpers it calls.
        if root && !matches!(f.contract_cases.as_slice(), [pin] if pin.starts_with("model:")) {
            return;
        }
        let outputs: Vec<_> = result.into_iter().chain(writes).map(Bv::var).collect();
        if outputs.is_empty() || f.params.len() > MAX_PARAMS {
            return;
        }
        if root {
            model.observe(st, id, f, snap, &outputs);
        }
        // A budget failure, unsupported body or recursive edge keeps the
        // ordinary modular summary. Never commit a partial set of returns.
        if let Some((binders, facts)) = model.expand(self.p, id, snap, &outputs) {
            st.binders.extend(binders);
            for fact in facts {
                st.fact(fact, SYMBOLIC_MODEL);
            }
        }
    }

    pub(super) fn model_return(&mut self, st: &State, result: Option<Term>, span: Span) -> R<()> {
        let model = self.models.as_mut().unwrap();
        let f = self.p.func(*model.stack.last().unwrap());
        let mut outputs = Vec::new();
        if f.ret != Ty::Unit {
            outputs.push(result.ok_or_else(|| shape(span, "missing model result"))?);
        }
        for param in f.params.iter().filter(|p| p.mode == ParamMode::RefMut) {
            outputs.push(
                st.cur[param.local.index()]
                    .clone()
                    .ok_or_else(|| shape(span, "missing model output"))?,
            );
        }
        if model.returns.len() >= MAX_RETURNS
            || st.binders.len() > MAX_STATEMENTS * 2
            || !st
                .facts
                .iter()
                .all(|h| charge(std::slice::from_ref(&h.term), &mut model.nodes))
            || !charge(&outputs, &mut model.nodes)
        {
            return Err(shape(span, "symbolic model expansion limit"));
        }
        // Reserve the output equations (variable and equality), conjunctions
        // and one disjunction node, even when the single-path form omits them.
        model.nodes = model
            .nodes
            .checked_sub(3 * outputs.len() + st.facts.len())
            .ok_or_else(|| shape(span, "symbolic model expansion limit"))?;
        model.returns.push(ReturnPath {
            binders: st.binders.clone(),
            facts: st.facts.iter().map(|h| h.term.clone()).collect(),
            outputs,
        });
        Ok(())
    }
}

impl Expansion {
    fn observe(
        &mut self,
        st: &mut State,
        id: FnId,
        f: &Func,
        snap: &[Option<Term>],
        outputs: &[Term],
    ) {
        // Congruence also works for large or recursive models. Retain
        // observations only on paths where they dominate the new call.
        let Some(inputs) = f
            .params
            .iter()
            .map(|p| snap[p.local.index()].clone())
            .collect::<Option<Vec<_>>>()
        else {
            return;
        };
        if !charge(&inputs, &mut self.observation_nodes) {
            return;
        }
        for old in st.observations.iter().filter(|obs| obs.id == id) {
            let premises = equalities(&old.inputs, &inputs);
            let conclusion = conj_keep(equalities(&old.outputs, outputs));
            let fact = if premises.is_empty() {
                conclusion
            } else {
                imp(conj_keep(premises), conclusion)
            };
            if !charge(std::slice::from_ref(&fact), &mut self.observation_nodes) {
                break;
            }
            st.facts.push(Hyp {
                origin: SYMBOLIC_MODEL.into(),
                term: fact,
            });
        }
        if st.observations.len() < MAX_OBSERVATIONS {
            st.observations.push(Observation {
                id,
                inputs,
                outputs: outputs.to_vec(),
            });
        }
    }

    fn expand(
        &mut self,
        p: &Program,
        id: FnId,
        snap: &[Option<Term>],
        outputs: &[Term],
    ) -> Option<(Vec<GoalBinder>, Vec<Term>)> {
        let f = p.func(id);
        if self.stack.contains(&id)
            || self.stack.len() >= MAX_DEPTH
            || f.locals.len() > MAX_STATEMENTS
            || self.nodes == 0
        {
            return None;
        }
        let body = f.body.as_deref()?;
        let mut blocks = vec![body];
        while let Some(block) = blocks.pop() {
            self.remaining = self.remaining.checked_sub(block.len())?;
            for s in block {
                match &s.kind {
                    StmtKind::If {
                        then_block,
                        else_block,
                        ..
                    } => blocks.extend([then_block.as_slice(), else_block]),
                    StmtKind::Switch { arms, .. } => {
                        blocks.extend(arms.iter().map(|a| a.body.as_slice()))
                    }
                    StmtKind::While { head, body, .. } => blocks.extend([head.as_slice(), body]),
                    _ => {}
                }
            }
        }
        let mut stack = self.stack.clone();
        stack.push(id);
        let mut inner = Exec::new(p, &f.locals, This::Fn(id));
        inner.models = Some(Box::new(Self {
            stack,
            remaining: self.remaining,
            nodes: self.nodes,
            observation_nodes: 0,
            returns: vec![],
        }));
        inner.entry.clone_from_slice(snap);
        let mut entry = State::new(f.locals.len());
        entry.cur.clone_from_slice(snap);
        let completion = inner.block(entry, body);
        let child = inner.models?;
        self.remaining = child.remaining;
        self.nodes = child.nodes;
        if completion.ok()?.is_some() || child.returns.is_empty() {
            return None;
        }

        // Shared prefixes use the very same binder IDs. Variables private
        // to a different arm remain unconstrained on the current path.
        let mut binders = BTreeMap::new();
        let mut paths = Vec::new();
        let single = child.returns.len() == 1;
        for ReturnPath {
            binders: locals,
            mut facts,
            outputs: actual,
        } in child.returns
        {
            if outputs.len() != actual.len() {
                return None;
            }
            for mut b in locals {
                b.source = SYMBOLIC_MODEL.into();
                binders.insert(b.bv.id, b);
            }
            facts.extend(equalities(outputs, &actual));
            if single {
                return Some((binders.into_values().collect(), facts));
            }
            paths.push(conjunction(&facts));
        }
        Some((binders.into_values().collect(), vec![disj(paths)]))
    }
}

fn equalities(left: &[Term], right: &[Term]) -> Vec<Term> {
    debug_assert_eq!(left.len(), right.len());
    left.iter()
        .zip(right)
        .filter(|(a, b)| a != b)
        .map(|(a, b)| eq(a.clone(), b.clone()))
        .collect()
}

fn conjunction(terms: &[Term]) -> Term {
    match terms {
        [] => Term::True,
        [one] => one.clone(),
        _ => {
            let (a, b) = terms.split_at(terms.len() / 2);
            and(conjunction(a), conjunction(b))
        }
    }
}

/// Bound the work copied into subsequent goals independently of the number
/// of Core instructions (a single instruction can contain a large literal).
fn charge(terms: &[Term], left: &mut usize) -> bool {
    let mut todo: Vec<_> = terms.iter().collect();
    while let Some(t) = todo.pop() {
        if *left == 0 {
            return false;
        }
        *left -= 1;
        match t {
            Term::Not(a)
            | Term::Neg(a)
            | Term::BNot(a)
            | Term::Proj(a, _)
            | Term::Forall(_, _, a)
            | Term::Exists(_, _, a) => todo.push(a),
            Term::Infix(_, a, b) | Term::Let(_, _, a, b) | Term::StructUpdate(a, _, b) => {
                todo.extend([a.as_ref(), b])
            }
            Term::Ite(c, a, b)
            | Term::CIte(_, c, a, b)
            | Term::Dite(_, c, a, b)
            | Term::CDite(_, _, c, a, b) => todo.extend([c.as_ref(), a, b]),
            Term::Match(s, arms) => {
                todo.push(s);
                todo.extend(arms.iter().map(|(_, t)| t));
            }
            Term::App(h, args) => {
                todo.push(h);
                todo.extend(args);
            }
            Term::ListLit(_, xs) => todo.extend(xs),
            Term::StructLit(_, fields) => todo.extend(fields.iter().map(|(_, t)| t)),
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
            | Term::NoneLit(_) => {}
        }
    }
    true
}
