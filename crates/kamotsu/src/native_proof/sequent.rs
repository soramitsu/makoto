//! Regenerate every conjunctive proof obligation. A certificate may choose a
//! translation per leaf, but must discharge all leaves in this fixed order.
use super::{context, quantifiers};
use ukehi::term::{imp, not, Carrier, Op, Term};
use ukehi::{DefinitionBodies, Goal};

const LIMIT: &str = "native proof limit: conjunctive subgoals";

pub(super) fn components(
    source: &Goal,
    definitions: &DefinitionBodies,
) -> Result<Vec<Goal>, String> {
    let mut reduced = source.clone();
    definitions.compute(&mut reduced);
    // Retain a large context when unfolding its many unrelated facts is too costly.
    let mut reduced = definitions.unfold(&reduced).unwrap_or(reduced);
    context::simplify(&mut reduced)?;
    let mut pending = vec![reduced];
    let mut leaves = Vec::new();
    let mut visits = 0;
    while let Some(g) = pending.pop() {
        visits += 1;
        if visits > 128 || leaves.len() + pending.len() > 64 {
            return Err(LIMIT.into());
        }
        let mut g = quantifiers::open(&g)?;
        match g.claim {
            Term::Infix(Op::And, a, b) => {
                g.claim = *b;
                let mut left = g.clone();
                left.claim = *a;
                pending.push(g);
                pending.push(left);
            }
            Term::Ite(c, a, b) | Term::CIte(Carrier::Prop, c, a, b) => {
                g.claim = imp(not((*c).clone()), *b);
                let mut yes = g.clone();
                yes.claim = imp(*c, *a);
                pending.push(g);
                pending.push(yes);
            }
            _ => leaves.push(g),
        }
    }
    Ok(leaves)
}
