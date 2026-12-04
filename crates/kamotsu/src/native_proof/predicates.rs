//! Expose nonrecursive predicate contracts while leaving their value arguments
//! intact. A concrete precondition (including its false/default path) is part
//! of the regenerated body. A length or an individual output cell can be
//! known even when its array has no complete concrete value.
use ukehi::term::{Carrier, Op, Term};
use ukehi::{DefinitionBodies, Goal};

fn expand(
    t: &mut Term,
    defs: &DefinitionBodies,
    depth: usize,
    calls: usize,
    fuel: &mut usize,
) -> Result<(), String> {
    if depth >= 128 {
        return Err("native proof limit: predicate depth".into());
    }
    *fuel = fuel
        .checked_sub(1)
        .ok_or("native proof limit: predicate observations")?;
    if calls < 3 {
        if let Term::App(f, _) = t {
            if matches!(f.as_ref(),Term::SpecFn{module,name} if defs.datatypes().signature(module,name).is_some_and(|(_,c)|*c==Carrier::Prop))
            {
                if let Ok(Some(mut body)) = defs.unfold_head(t) {
                    expand(&mut body, defs, depth + 1, calls + 1, fuel)?;
                    *t = body;
                    return Ok(());
                }
            }
        }
    }
    let mut child = |x: &mut Term| expand(x, defs, depth + 1, calls, fuel);
    match t {
        Term::Infix(Op::And | Op::Or | Op::Imp | Op::Iff, a, b) => {
            child(a)?;
            child(b)?;
        }
        Term::Forall(_, _, p) | Term::Exists(_, _, p) | Term::Not(p) | Term::Let(_, _, _, p) => {
            child(p)?
        }
        Term::Ite(p, a, b)
        | Term::CIte(_, p, a, b)
        | Term::Dite(_, p, a, b)
        | Term::CDite(_, _, p, a, b) => {
            child(p)?;
            child(a)?;
            child(b)?;
        }
        Term::Match(_, arms) => {
            for (_, p) in arms {
                child(p)?;
            }
        }
        _ => {}
    }
    Ok(())
}

pub(super) fn expose(source: &Goal, defs: &DefinitionBodies) -> Result<Goal, String> {
    let mut g = source.clone();
    let mut fuel = 50_000;
    expand(&mut g.claim, defs, 0, 0, &mut fuel)?;
    for h in &mut g.hyps {
        expand(&mut h.term, defs, 0, 0, &mut fuel)?;
    }
    Ok(g)
}

pub(super) fn ground(source: &Goal, defs: &DefinitionBodies) -> Result<Goal, String> {
    let mut g = expose(source, defs)?;
    if !defs.evaluate_context(&mut g) {
        return Err("no concrete predicate observations".into());
    }
    Ok(g)
}
