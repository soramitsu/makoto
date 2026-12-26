//! A preorder proof tree. Replay obtains every premise, binder, branch and
//! conclusion from its current sequent. The tree only selects inference rules
//! and leaf translations. Every leaf contributes ordinary kernel witnesses.
mod invert;
pub(super) fn inverted_goals(g: &Goal, defs: &DefinitionBodies) -> R<Vec<Goal>> {
    invert::split_goals(g, defs)
}
pub(super) fn contract_goals(g: &Goal, defs: &DefinitionBodies) -> R<Vec<Goal>> {
    invert::contract_goals(g, defs)
}
mod length_joins;
mod logic;
pub(super) use logic::refutation;
mod observed;
use super::{
    cases, instantiate, matrices, predicates, quantifiers, records, witness, Branches, Translation,
};
use observed::Kind;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeSet, HashSet};
use ukehi::term::{app1, eq, imp, int, not, Bid, Bv, Carrier, Op, Term};
use ukehi::{DefinitionBodies, Goal, GoalBinder};

#[derive(Clone, Copy, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub(super) enum Step {
    By(Translation),
    Guards,
    Intro,
    Split(u16),
    Premise(u16),
    Codec,
    Refute,
    Invert,
    Specialize(u16, u16),
    WitnessVar(u16),
    Exists(i16),
    Left,
    Right,
    Contracts,
    Call(u16),
    Condition(u16),
    Recurrence,
    Records,
}
const LIMIT: &str = "native proof limit: derivation tree";
const MAX_STEPS: usize = 128;
type R<T> = Result<T, String>;

fn normalize(mut g: Goal) -> R<Goal> {
    cases::simplify(&mut g, &[])?;
    cases::propagate_constructors(&mut g)?;
    Ok(g)
}
fn sub(g: &Goal, t: Term) -> Goal {
    let mut g = g.clone();
    g.claim = t;
    g
}
fn alternatives(b: &GoalBinder, defs: &DefinitionBodies) -> R<Vec<(Option<GoalBinder>, Term)>> {
    let values = match &b.carrier {
        Carrier::Bool => vec![Term::BTrue, Term::BFalse],
        Carrier::Named { module, name } => defs
            .datatypes()
            .variants(&b.carrier)
            .filter(|v| !v.is_empty() && v.len() <= 8)
            .ok_or(LIMIT)?
            .iter()
            .map(|v| Term::Ctor {
                module: module.clone(),
                ty: name.clone(),
                variant: v.clone(),
            })
            .collect(),
        Carrier::Option(c) => {
            let x = Bv::new("payload");
            let some = app1("some", x.var());
            return Ok(vec![
                (
                    Some(GoalBinder {
                        bv: x,
                        carrier: (**c).clone(),
                        source: "arbitrary option payload".into(),
                    }),
                    some,
                ),
                (None, Term::NoneLit((**c).clone())),
            ]);
        }
        _ => return Err("non-finite constructor split".into()),
    };
    Ok(values.into_iter().map(|v| (None, v)).collect())
}
fn expand(step: Step, g: &Goal, defs: &DefinitionBodies) -> R<Vec<Goal>> {
    super::single_scope(g)?;
    let gs = match step {
        Step::By(_) => return Err("leaf used as an inference".into()),
        Step::Guards => {
            let mut part = g.clone();
            super::frames::simplify_guards(&mut part);
            vec![part]
        }

        Step::Call(i) => observed::apply(g, Kind::Call, i, defs)?,
        Step::Condition(i) => observed::apply(g, Kind::Condition, i, defs)?,
        Step::Invert => vec![invert::prepare(g, defs)?],
        Step::Refute => vec![logic::refutation(g, defs)?],
        Step::Specialize(h, v) => vec![logic::specialize(g, h, v, defs)?],
        Step::WitnessVar(i) => {
            let x = g.binders.get(usize::from(i)).ok_or(LIMIT)?;
            let Term::Exists(b, c, body) = &g.claim else {
                return Err(LIMIT.into());
            };
            vec![sub(g, defs.instantiate_scoped(g, b, c, body, &x.bv)?)]
        }
        Step::Codec => vec![super::codec::strengthen(g, defs)?],
        Step::Premise(i) => {
            let index = usize::from(i);
            let h = g.hyps.get(index).ok_or("invalid premise index")?;
            match &h.term {
                Term::Exists(..) => vec![defs.open_existential(g, index)?],
                Term::Infix(Op::Or, a, b) => [a, b]
                    .into_iter()
                    .map(|p| {
                        let mut part = g.clone();
                        part.hyps[index].term = (**p).clone();
                        part
                    })
                    .collect(),
                Term::Infix(Op::And, a, b) => {
                    let mut part = g.clone();
                    part.hyps[index].term = (**a).clone();
                    part.hyps.push(ukehi::Hyp {
                        term: (**b).clone(),
                        origin: "conjunction premise".into(),
                    });
                    vec![part]
                }
                _ => {
                    return Err(
                        "expected an existential, disjunctive or conjunctive premise".into(),
                    )
                }
            }
        }
        Step::Contracts => vec![predicates::expose(g, defs)?],
        Step::Recurrence => vec![defs.recursive_equations(g)?],
        Step::Records => vec![records::relational(g, defs)?],
        Step::Left | Step::Right => {
            let Term::Infix(Op::Or, a, b) = &g.claim else {
                return Err("expected a disjunctive conclusion".into());
            };
            vec![sub(
                g,
                if matches!(step, Step::Left) {
                    (**a).clone()
                } else {
                    (**b).clone()
                },
            )]
        }
        Step::Exists(v) => {
            let Term::Exists(x, Carrier::Int, body) = &g.claim else {
                return Err("expected an integer existential".into());
            };
            let outer = g.binders.iter().map(|b| b.bv.id).collect();
            let t = instantiate::instance(body, &[(x.id, &int(v))], &outer, 0, &mut 8192)?
                .ok_or(LIMIT)?;
            vec![sub(g, t)]
        }
        Step::Intro => {
            let p = quantifiers::open_frames(g)?;
            match &p.claim {
                Term::Infix(Op::And, a, b) => vec![sub(&p, (**a).clone()), sub(&p, (**b).clone())],
                Term::Infix(Op::Iff, a, b) => vec![
                    sub(&p, imp((**a).clone(), (**b).clone())),
                    sub(&p, imp((**b).clone(), (**a).clone())),
                ],
                Term::Not(x) => vec![sub(&p, imp((**x).clone(), Term::False))],
                Term::Ite(c, a, b) | Term::CIte(Carrier::Prop, c, a, b) => vec![
                    sub(&p, imp((**c).clone(), (**a).clone())),
                    sub(&p, imp(not((**c).clone()), (**b).clone())),
                ],
                _ if p.claim != g.claim => vec![p],
                _ => return Err("no right introduction".into()),
            }
        }
        Step::Split(i) => {
            let b = g
                .binders
                .get(i as usize)
                .ok_or("invalid constructor binder")?;
            alternatives(b, defs)?
                .into_iter()
                .map(|(fresh, value)| {
                    let mut part = g.clone();
                    if let Some(v) = fresh {
                        part.binders.push(v);
                    }
                    cases::simplify(&mut part, &[eq(b.bv.var(), value)])?;
                    defs.compute(&mut part);
                    Ok(part)
                })
                .collect::<R<Vec<_>>>()?
        }
    };
    gs.into_iter().map(normalize).collect()
}
pub(super) fn numeric_match_cases(g: &Goal, defs: &DefinitionBodies) -> R<Vec<Goal>> {
    let mut todo: Vec<_> = g.hyps.iter().map(|h| &h.term).collect();
    let mut budget = 8192usize;
    while let Some(t) = todo.pop() {
        budget = budget.checked_sub(1).ok_or(LIMIT)?;
        if let Term::Match(s, arms) = t {
            if let Term::Var(id) = s.as_ref() {
                if arms.len() >= 2 && arms.iter().all(|(_, v)| matches!(v, Term::Int(_))) {
                    if let Some(i) = g.binders.iter().position(|b| {
                        b.bv.id == *id && defs.datatypes().variants(&b.carrier).is_some()
                    }) {
                        return expand(Step::Split(u16::try_from(i).map_err(|_| LIMIT)?), g, defs);
                    }
                }
            }
        }
        todo.extend(cases::children(t));
    }
    Err("no observed numeric enumeration match".into())
}
fn split_candidates(g: &Goal, defs: &DefinitionBodies) -> Vec<u16> {
    let mut todo = vec![&g.claim];
    let mut seen = HashSet::new();
    let mut positions = Vec::new();
    let mut work = 3000;
    let mut add = |id: Bid| {
        if !seen.insert(id) {
            return;
        }
        if let Some((i, b)) = g.binders.iter().enumerate().find(|(_, b)| b.bv.id == id) {
            if matches!(b.carrier, Carrier::Bool | Carrier::Option(_))
                || defs.datatypes().variants(&b.carrier).is_some()
            {
                if let Ok(i) = u16::try_from(i) {
                    positions.push(i);
                }
            }
        }
    };
    if let Some(id) = super::frames::joined_option(g) {
        add(id);
    }
    for phase in 0..2 {
        while let Some(t) = todo.pop() {
            if work == 0 {
                break;
            }
            work -= 1;
            match t {
                Term::Match(s, arms) => {
                    if let Term::Var(id) = s.as_ref() {
                        add(*id);
                    }
                    todo.extend(arms.iter().map(|(_, v)| v));
                    todo.push(s);
                }
                Term::Var(id) if phase == 0 => add(*id),
                _ => todo.extend(cases::children(t)),
            }
        }
        todo.extend(g.hyps.iter().map(|h| &h.term));
    }
    positions
}
pub(super) fn replay(
    g: &Goal,
    defs: &DefinitionBodies,
    steps: &[Step],
    limit: usize,
) -> R<Branches> {
    if steps.is_empty() || steps.len() > MAX_STEPS {
        return Err(LIMIT.into());
    }
    let start = if matches!(steps.first(), Some(Step::Guards)) {
        g.clone()
    } else {
        normalize(g.clone())?
    };
    let mut pending = vec![(start, 0)];
    let mut rows = Vec::new();
    for &s in steps {
        let (p, d) = pending.pop().ok_or("trailing native derivation step")?;
        if d > 12 {
            return Err(LIMIT.into());
        }
        if let Step::By(t) = s {
            let (part, _) = matrices(t, defs, &p)?;
            rows.extend(part);
            if rows.len() > limit {
                return Err("derivation witnesses missing".into());
            }
        } else {
            let parts = expand(s, &p, defs)?;
            if parts.is_empty() || pending.len() + parts.len() > MAX_STEPS {
                return Err(LIMIT.into());
            }
            pending.extend(parts.into_iter().rev().map(|p| (p, d + 1)));
        }
    }
    if !pending.is_empty() {
        return Err("incomplete native derivation tree".into());
    }
    Ok(rows)
}
struct Search {
    cost: usize,
    steps: Vec<Step>,
    weights: Vec<Vec<u64>>,
    /// Whether to open a claim whose quantifier also occurs in a premise. The premise can
    /// prove the closed claim directly, and the opened goal can use up the whole budget.
    copies: bool,
    /// Whether the search left such a claim closed.
    closed: bool,
}
impl Search {
    fn new(steps: Vec<Step>, copies: bool) -> Self {
        Self {
            cost: 24,
            steps,
            weights: vec![],
            copies,
            closed: false,
        }
    }
    fn solve(
        &mut self,
        g: &Goal,
        defs: &DefinitionBodies,
        d: usize,
        used: &BTreeSet<u16>,
        transformed: u16,
    ) -> bool {
        if d > 8 || self.steps.len() >= MAX_STEPS || self.cost == 0 {
            return false;
        }
        self.cost -= 1;
        for t in [
            Translation::Bounds,
            Translation::Congruence,
            Translation::PointwiseStore,
            Translation::Direct,
            Translation::Thin,
            Translation::IntegerRelations,
            Translation::Frames,
            Translation::ReadChain,
            Translation::PackedWord,
            Translation::FrameObservations,
            Translation::GuardedCalculation,
            Translation::RejectedCell,
            Translation::CallFootprint,
            Translation::FrameReturn,
            Translation::CopyStep,
            Translation::Abstract,
            Translation::Recursive,
            Translation::RecursiveCore,
            Translation::FunctionBounds,
            Translation::IntegerCuts,
            Translation::ArithmeticClasses,
            Translation::Focused,
            Translation::Sliced,
            Translation::Grounded,
        ] {
            if let Ok(w) = witness(t, defs, g) {
                self.steps.push(Step::By(t));
                self.weights.extend(w);
                return true;
            }
        }
        let mut actions = vec![Step::Intro];
        if let Term::Exists(_, c, _) = &g.claim {
            for (i, _) in g
                .binders
                .iter()
                .enumerate()
                .rev()
                .filter(|(_, b)| b.carrier == *c)
                .take(3)
            {
                if let Ok(i) = u16::try_from(i) {
                    actions.push(Step::WitnessVar(i));
                }
            }
        }
        if matches!(g.claim, Term::Exists(_, Carrier::Int, _)) {
            actions.extend((0..=10).map(Step::Exists));
        }
        if matches!(g.claim, Term::Infix(Op::Or, _, _)) {
            actions.extend([Step::Left, Step::Right]);
        }
        if transformed & 64 == 0 && matches!(g.claim, Term::Not(..) | Term::Infix(Op::Or, ..)) {
            actions.push(Step::Refute);
        }
        if transformed & 128 == 0 {
            for (j, x) in g.binders.iter().enumerate().rev().take(2) {
                // Named values can carry a well-formedness guard. Match the
                // conclusion for search only. Specialize retains the entire
                // implication, so the leaf must still establish its premise.
                if matches!(x.carrier, Carrier::Named { .. })
                    && matches!(g.claim, Term::Infix(Op::Eq, ..))
                {
                    for (i, h) in g.hyps.iter().enumerate().rev().take(32) {
                        let Term::Forall(b, c, body) = &h.term else { continue };
                        let conclusion = match body.as_ref() {
                            Term::Infix(Op::Imp, _, rhs) => rhs.as_ref(),
                            t => t,
                        };
                        if *c == x.carrier
                            && matches!(conclusion, Term::Infix(Op::Eq, ..))
                            && defs.instantiate_scoped(g, b, c, conclusion, &x.bv)
                                .is_ok_and(|instance| instance == g.claim)
                        {
                            if let (Ok(i), Ok(j)) = (u16::try_from(i), u16::try_from(j)) {
                                actions.push(Step::Specialize(i, j));
                            }
                            break;
                        }
                    }
                }
                for (i,_) in g.hyps.iter().enumerate().rev().filter(|(_,h)|matches!(&h.term, Term::Forall(_,c,body) if *c==x.carrier && matches!(body.as_ref(),Term::Not(..)))).take(2) {
                    if let (Ok(i),Ok(j)) = (u16::try_from(i),u16::try_from(j)) {actions.push(Step::Specialize(i,j));}
                }
            }
        }
        if transformed & 32 == 0 {
            actions.push(Step::Codec);
        }
        for (i, _) in g
            .hyps
            .iter()
            .enumerate()
            .rev()
            .filter(|(_, h)| matches!(h.term, Term::Exists(..) | Term::Infix(Op::Or, ..)))
            .take(3)
        {
            if let Ok(index) = u16::try_from(i) {
                actions.push(Step::Premise(index));
            }
        }
        actions.extend(
            split_candidates(g, defs)
                .into_iter()
                .filter(|i| !used.contains(i))
                .take(2)
                .map(Step::Split),
        );
        if transformed & 8 == 0 && !observed::collect(g, Kind::Call).is_empty() {
            actions.push(Step::Call(0));
        }
        if transformed & 16 == 0 && !observed::collect(g, Kind::Condition).is_empty() {
            actions.push(Step::Condition(0));
        }
        if transformed & 1 == 0 {
            actions.push(Step::Contracts);
        }
        if transformed & 2 == 0 {
            actions.push(Step::Records);
        }
        if transformed & 4 == 0 {
            actions.push(Step::Recurrence);
        }
        // General refutation can expand many contracts. Try observed calls and
        // constructor premises before spending the finite search budget on it.
        if transformed & 256 == 0 && matches!(g.claim, Term::Not(..) | Term::False | Term::App(..))
        {
            actions.push(Step::Invert);
        }
        for step in actions {
            if self.cost == 0 {
                break;
            }
            if !self.copies && matches!(step, Step::Intro) && quantifiers::opens_a_copy(g) {
                self.closed = true;
                continue;
            }
            let Ok(parts) = expand(step, g, defs) else {
                continue;
            };
            if parts.is_empty() || (parts.len() == 1 && parts[0] == *g) {
                continue;
            }
            let (n, w) = (self.steps.len(), self.weights.len());
            self.steps.push(step);
            let mut used = used.clone();
            let flag = match step {
                Step::Split(i) => {
                    used.insert(i);
                    0
                }
                Step::Codec => 32,
                Step::Refute => 64,
                Step::Invert => 256,
                Step::Specialize(..) => 128,
                Step::Call(_) => 8,
                Step::Condition(_) => 16,
                Step::Contracts => 1,
                Step::Records => 2,
                Step::Recurrence => 4,
                _ => 0,
            };
            if parts
                .iter()
                .all(|p| self.solve(p, defs, d + 1, &used, transformed | flag))
            {
                return true;
            }
            self.steps.truncate(n);
            self.weights.truncate(w);
        }
        false
    }
}

pub(super) fn produce(g: &Goal, defs: &DefinitionBodies) -> Option<(Vec<Step>, Vec<Vec<u64>>)> {
    if g.hyps.len() <= 256 && super::frames::joined_option(g).is_some() {
        let mut guarded = Search::new(vec![Step::Guards], false);
        if let Ok(parts) = expand(Step::Guards, g, defs) {
            if let [start] = parts.as_slice() {
                if guarded.solve(start, defs, 1, &BTreeSet::new(), 0) {
                    return Some((guarded.steps, guarded.weights));
                }
            }
        }
    }
    let start = normalize(g.clone()).ok()?;
    for copies in [false, true] {
        let mut search = Search::new(vec![], copies);
        if search.solve(&start, defs, 0, &BTreeSet::new(), 0) {
            return Some((search.steps, search.weights));
        }
        if !search.closed {
            break;
        }
    }
    length_joins::produce(&start, defs)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Opening a claim that a premise also contains must not use the first search budget.
    #[test]
    fn a_claim_that_a_premise_repeats_is_opened_last() {
        use ukehi::term::le;
        let forall = |b: &Bv, body| Term::Forall(b.clone(), Carrier::Int, Box::new(body));
        let (x, i) = (Bv::new("x"), Bv::new("i"));
        let all = forall(&i, le(x.var(), i.var()));
        let goal = |premise| Goal {
            binders: vec![GoalBinder {
                bv: x.clone(),
                carrier: Carrier::Int,
                source: String::new(),
            }],
            hyps: vec![ukehi::Hyp {
                term: imp(eq(x.var(), int(0)), premise),
                origin: String::new(),
            }],
            claim: all.clone(),
        };
        let defs = DefinitionBodies::default();
        let search = |g: &Goal, copies| {
            let mut s = Search::new(vec![], copies);
            let found = s.solve(g, &defs, 0, &BTreeSet::new(), 0);
            (found, s.closed)
        };
        let copied = goal(all.clone());
        assert!(quantifiers::opens_a_copy(&copied));
        assert_eq!(search(&copied, false), (false, true));
        assert_eq!(search(&copied, true), (false, false));
        assert!(produce(&copied, &defs).is_none());
        let j = Bv::new("j");
        let own = goal(forall(&j, le(x.var(), j.var())));
        assert!(!quantifiers::opens_a_copy(&own));
        assert_eq!(search(&own, false), (false, false));
    }

    #[test]
    fn left_rules_preserve_all_disjuncts_and_arbitrary_existential_witnesses() {
        use ukehi::term::{infix, le};
        let b = Bv::new("hidden");
        let x = Bv::new("x");
        let hyp = |term| ukehi::Hyp {
            term,
            origin: String::new(),
        };
        let defs = DefinitionBodies::default();
        let mut g = Goal {
            binders: vec![GoalBinder {
                bv: x.clone(),
                carrier: Carrier::Int,
                source: String::new(),
            }],
            hyps: vec![hyp(Term::Exists(
                b.clone(),
                Carrier::Int,
                Box::new(infix(Op::And, le(int(0), b.var()), eq(x.var(), b.var()))),
            ))],
            claim: le(int(0), x.var()),
        };
        let by = Step::By(Translation::Direct);
        let check = |g: &Goal, steps: &[Step]| {
            replay(g, &defs, steps, 8).is_ok_and(|branches| {
                branches.iter().all(|r| {
                    super::super::search::refute(r)
                        .is_some_and(|w| super::super::kernel::check(r, &w).unwrap())
                })
            })
        };
        assert!(check(&g, &[Step::Premise(0), by]));
        g.claim = eq(x.var(), int(0));
        assert!(!check(&g, &[Step::Premise(0), by]));
        g.hyps[0] = hyp(infix(Op::Or, eq(x.var(), int(0)), eq(x.var(), int(3))));
        assert!(!check(&g, &[Step::Premise(0), by, by]));
        g.claim = le(x.var(), int(3));
        assert!(check(&g, &[Step::Premise(0), by, by]));
        assert!(replay(&g, &defs, &[Step::Premise(0), by], 8).is_err());
    }

    #[test]
    fn accepts_only_a_complete_preorder_derivation_of_the_original_claim() {
        let x = Bv::new("flag");
        let g = Goal {
            binders: vec![GoalBinder {
                bv: x.clone(),
                carrier: Carrier::Bool,
                source: String::new(),
            }],
            hyps: vec![],
            claim: ukehi::term::infix(Op::Or, eq(x.var(), Term::BTrue), eq(x.var(), Term::BFalse)),
        };
        let defs = DefinitionBodies::default();
        let by = Step::By(Translation::Direct);
        let rows = replay(&g, &defs, &[Step::Split(0), by, by], 2).unwrap();
        assert_eq!(rows.len(), 2);
        assert!(rows.iter().all(|r| super::super::search::refute(r)
            .is_some_and(|w| super::super::kernel::check(r, &w).unwrap())));
        assert!(replay(&g, &defs, &[Step::Split(0), by], 2).is_err());
        assert!(replay(&g, &defs, &[Step::Split(0), by, by, by], 3).is_err());
        assert!(replay(&g, &defs, &[Step::Split(1), by, by], 2).is_err());
        assert!(replay(&g, &defs, &[Step::By(Translation::Tree)], 1).is_err());
        let wrong = sub(&g, eq(x.var(), Term::BTrue));
        let rows = replay(&wrong, &defs, &[Step::Split(0), by, by], 2).unwrap();
        assert!(rows
            .iter()
            .any(|r| super::super::search::refute(r).is_none()));
    }
}
