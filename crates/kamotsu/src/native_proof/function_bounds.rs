//! Inclusive input boxes select a bounded evaluation of integer declarations.
//! The resulting enclosure is a conditional fact about the observed call. Its
//! guard stays in the goal unless independently established by the range pass.
use super::{abstraction, cases, congruence, integers, ranges, Branches};
use std::collections::HashSet;
use ukehi::term::{and, conj, eq, imp, int, le, Carrier, Term};
use ukehi::{DefinitionBodies, Goal, Hyp};

fn facts(source: &Goal, defs: &DefinitionBodies, precise: bool) -> Result<Vec<Term>, String> {
    let outer = source.binders.iter().map(|b| b.bv.id).collect();
    let mut todo: Vec<_> = source.hyps.iter().map(|h| &h.term).collect();
    todo.push(&source.claim);
    let mut seen = HashSet::new();
    let mut result = Vec::new();
    let mut check = source.clone();
    let mut cpu = 30_000usize;
    while let Some(call) = todo.pop() {
        cpu = cpu
            .checked_sub(1)
            .ok_or("native proof limit: integer function observations")?;
        todo.extend(cases::children(call));
        let Term::App(head, args) = call else {
            continue;
        };
        let Term::SpecFn { module, name } = head.as_ref() else {
            continue;
        };
        if !defs
            .datatypes()
            .signature(module, name)
            .is_some_and(|(a, r)| *r == Carrier::Int && a.iter().all(|x| *x == Carrier::Int))
        {
            continue;
        }
        if seen.len() >= 16
            || !cases::closed_outer(call, &outer, None, &mut 128)
            || !seen.insert(call)
        {
            continue;
        }
        if let Some(rhs) = defs.integer_equation(module, name, args.clone(), &outer) {
            result.push(eq(call.clone(), rhs));
        }
        if precise {
            if let Some(boxes) = ranges::argument_box(source, args) {
                if let Some((lo, hi)) = defs.integer_image(module, name, boxes) {
                    result.push(and(le(int(lo), call.clone()), le(call.clone(), int(hi))));
                }
            }
        }
        let caps: &[i128] = if precise {
            &[7, 8, 10, 64]
        } else {
            &[u64::MAX as i128, 10]
        };
        for &cap in caps {
            let mut inputs = Vec::new();
            let mut guards = Vec::new();
            for x in args {
                if let Term::Int(n) = x {
                    let Ok(n) = i128::try_from(n) else {
                        break;
                    };
                    inputs.push((n, n));
                } else {
                    inputs.push((0, cap));
                    guards.push(and(le(int(0), x.clone()), le(x.clone(), int(cap))));
                }
            }
            if inputs.len() != args.len() {
                continue;
            }
            let Some((l, h)) = defs.integer_image(module, name, inputs) else {
                continue;
            };
            let guard = conj(guards);
            let image = if l == h {
                eq(call.clone(), int(l))
            } else {
                and(le(int(l), call.clone()), le(call.clone(), int(h)))
            };
            check.claim = guard.clone();
            result.push(if guard == Term::True || ranges::establish(&check) {
                image
            } else {
                imp(guard, image)
            });
            if check.claim == Term::True {
                break;
            }
        }
    }
    Ok(result)
}

pub(super) fn matrices(
    source: &Goal,
    defs: &DefinitionBodies,
) -> Result<(Branches, Option<String>), String> {
    let mut g = source.clone();
    cases::simplify(&mut g, &[])?;
    let laws = facts(&g, defs, false)?;
    if laws.is_empty() {
        return Err("no observed integer-valued specification call".into());
    }
    g.hyps.extend(laws.into_iter().map(|term| Hyp {
        origin: "integer declaration equation or range".into(),
        term,
    }));
    if ranges::establish(&g) || congruence::ordered(&g) {
        return Ok((vec![vec![vec![-1]]], None));
    }
    integers::facts(&mut g)?;
    if congruence::ordered(&g) {
        return Ok((vec![vec![vec![-1]]], None));
    }
    abstraction::matrices(&g, defs)
}

/// Apply the same declaration equations after Boolean SSA propagation, using
/// actual operand bounds to establish a range on the high word before packing.
pub(super) fn words(
    source: &Goal,
    defs: &DefinitionBodies,
) -> Result<(Branches, Option<String>), String> {
    let mut g = source.clone();
    super::frames::simplify_guards(&mut g);
    cases::simplify(&mut g, &[])?;
    super::context::simplify(&mut g)?;
    let laws = facts(&g, defs, true)?;
    if laws.is_empty() {
        return Err("no observed integer declaration in word bounds".into());
    }
    g.hyps.extend(laws.into_iter().map(|term| Hyp {
        term,
        origin: "conditional declaration bound".into(),
    }));
    super::packed::normalize(&mut g)?;
    integers::facts(&mut g)?;
    if let Ok(m) = congruence::arithmetic::matrices(&g, defs) {
        return Ok(m);
    }
    abstraction::matrices(&g, defs)
}
