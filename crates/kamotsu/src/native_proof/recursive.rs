//! Replay guarded equations and every conjunct of a sufficient recursive branch.
use super::{
    congruence, context, instantiate, linear_slice, prefix_copy, quantifiers, ranges, records,
    stored_cells, Branches, Translation,
};
use ukehi::term::{Op, Term};
use ukehi::{DefinitionBodies, Goal};
#[path = "finite_recursion.rs"]
mod finite_recursion;
#[path = "recursive_path.rs"]
mod path;
#[path = "prefix_fold.rs"]
mod prefix_fold;
#[path = "refuted_predicate.rs"]
mod refuted_predicate;

fn call(t: &Term) -> bool {
    matches!(t,Term::App(f,_) if matches!(f.as_ref(),Term::SpecFn{..}))
}
fn established(g: &Goal, defs: &DefinitionBodies) -> bool {
    if ranges::establish(g)
        || congruence::establish(g)
        || congruence::ordered(g)
        || records::relational(g, defs).is_ok_and(|p| congruence::ordered(&p))
    {
        return true;
    }
    let Term::Infix(Op::Eq, l, r) = &g.claim else {
        return false;
    };
    if !call(l) && !call(r) {
        return false;
    }
    if defs.outer_equation(g).is_some_and(|p| {
        congruence::ordered(&p)
            || records::relational(&p, defs).is_ok_and(|r| congruence::ordered(&r))
    }) {
        return true;
    }
    // Discharge a remaining function argument equality by one additional
    // canonical equation layer, with no recursive dispatch to this checker.
    defs.recursive_equations(g).is_ok_and(|p| {
        congruence::ordered(&p)
            || records::relational(&p, defs).is_ok_and(|r| congruence::ordered(&r))
    })
}

/// Use the unchanged proposition to admit either guarded branch from the
/// observed recursive hypotheses. Search and replay select this independently.
pub(super) fn core(
    definitions: &DefinitionBodies,
    goal: &Goal,
) -> Result<(Branches, Option<String>), String> {
    let mut input = goal.clone();
    context::simplify(&mut input)?;
    let expanded = definitions.core_recursive_equations(&input)?;
    if congruence::establish(&expanded) || congruence::ordered(&expanded) {
        return Ok((vec![vec![vec![-1]]], None));
    }
    super::matrices(Translation::Focused, definitions, &expanded)
}

pub(super) fn matrices(
    definitions: &DefinitionBodies,
    goal: &Goal,
) -> Result<(Branches, Option<String>), String> {
    if let Some(rows) = stored_cells::symbolic_hit(goal, definitions) {
        return Ok((rows, None));
    }
    if let Some(rows) = finite_recursion::matrices(goal, definitions) {
        return Ok((rows, None));
    }
    if let Some(rows) = refuted_predicate::matrices(goal, definitions)
        .or_else(|| refuted_predicate::contract(goal, definitions))
        .or_else(|| refuted_predicate::construction(goal, definitions))
    {
        return Ok((rows, None));
    }
    let mut inputs = goal.clone();
    context::simplify(&mut inputs)?;
    if let Some(rows) = prefix_fold::matrices(&inputs, definitions) {
        return Ok((rows, None));
    }
    let mut expanded = if let Some(sufficient) = prefix_copy::sufficient(&inputs) {
        sufficient
    } else {
        let previous = inputs.hyps.len();
        inputs = quantifiers::open_frames(&inputs)?;
        if let Some(rows) = path::matrices(&inputs, definitions) {
            return Ok((rows, None));
        }
        if let Term::Not(p) = &inputs.claim {
            if matches!(p.as_ref(), Term::Forall(..)) {
                inputs.hyps.push(ukehi::Hyp {
                    term: *p.clone(),
                    origin: "negated universal premise".into(),
                });
                inputs.claim = Term::False;
            }
        }
        if instantiate::branch_reads(&mut inputs, previous)? && congruence::ordered(&inputs) {
            return Ok((vec![vec![vec![-1]]], None));
        }
        let direct = definitions.outer_predicate(&inputs).and_then(|mut g| {
            let original = g.claim.clone();
            prefix_copy::function_ranges(&mut g);
            (g.claim != original).then_some(g)
        });
        if let Some(predicate) = direct {
            predicate
        } else {
            if call(&inputs.claim) {
                inputs.claim = ukehi::term::infix(Op::Iff, Term::True, inputs.claim);
            }
            definitions.recursive_equations(&inputs)?
        }
    };
    prefix_copy::function_ranges(&mut expanded);
    match finish(definitions, &expanded) {
        // Retain the original branch order and binder identities for every
        // previously replayable matrix. Only a rejected scope collision can
        // retry the same predicate with distinct local binder identities.
        Err(reason) if matches!(reason.as_str(),
            "colliding datatype binder" | "quantified option payload collides with an active binder"
        ) => {
            expanded.claim = definitions.separate_predicate_claim(&expanded).ok_or(reason)?;
            finish(definitions, &expanded)
        }
        result => result,
    }
}

fn finish(
    definitions: &DefinitionBodies,
    expanded: &Goal,
) -> Result<(Branches, Option<String>), String> {
    if congruence::establish(expanded) {
        return Ok((vec![vec![vec![-1]]], None));
    }
    if !matches!(expanded.claim, Term::Infix(Op::And, ..)) {
        if congruence::ordered(expanded)
            || definitions
                .unfold(expanded)
                .is_ok_and(|g| congruence::ordered(&g))
        {
            return Ok((vec![vec![vec![-1]]], None));
        }
    }
    if matches!(expanded.claim, Term::Infix(Op::And, ..)) {
        // A sufficient branch condition may combine an arithmetic
        // domain guard with equalities of list and record fields.
        // Replay every conjunct with its own counterexample matrix.
        let mut pending = vec![&expanded.claim];
        let mut branches = Vec::new();
        let mut notes = None;
        let mut count = 0;
        while let Some(claim) = pending.pop() {
            count += 1;
            if count > 64 {
                return Err("native proof limit: recursive equality conjuncts".into());
            }
            if let Term::Infix(Op::And, l, r) = claim {
                pending.extend([r.as_ref(), l.as_ref()]);
                continue;
            }
            let mut part = expanded.clone();
            part.claim = claim.clone();
            if matches!(part.claim, Term::Forall(..)) {
                part = quantifiers::open_frames(&part)?;
                if let Term::Infix(Op::Eq, l, r) = &part.claim {
                    let read = |t: &Term| match t {
                        Term::App(f, xs) if f.as_ref() == &Term::Const("Makoto.Seq.get") => {
                            match xs.as_slice() {
                                [_, Term::Var(v)] => Some(*v),
                                _ => None,
                            }
                        }
                        _ => None,
                    };
                    if let Some(i) = read(l).or_else(|| read(r)) {
                        instantiate::point_observation(&mut part, i)?;
                    }
                }
            }
            stored_cells::on_claim(&mut part);
            if established(&part, definitions) {
                branches.push(vec![vec![-1]]);
            } else if let Some(rows) = linear_slice::branches(&part) {
                branches.extend(rows);
            } else {
                let (rows, detail) = super::matrices(Translation::Focused, definitions, &part)?;
                branches.extend(rows);
                if notes.is_none() {
                    notes = detail;
                }
            }
            if branches.len() > 128 {
                return Err("native proof limit: recursive equality branches".into());
            }
        }
        return Ok((branches, notes));
    }
    // The exact equations preserve the scalar guards of the recursive branch.
    // Replay each integer class counterexample when congruence needs arithmetic.
    if expanded.hyps.len() <= 256 {
        let mut scalar = expanded.clone();
        if context::simplify(&mut scalar).is_ok() {
            instantiate::bounded_endpoints(&mut scalar)?;
            if congruence::ordered(&scalar) {
                return Ok((vec![vec![vec![-1]]], None));
            }
            if let Ok(cases) = congruence::arithmetic::matrices(&scalar, definitions) {
                return Ok(cases);
            }
        }
    }
    super::matrices(Translation::Focused, definitions, expanded)
}
