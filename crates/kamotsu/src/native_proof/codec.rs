//! Functional dependence for two positive observations of the same canonical
//! radix encoding. Only the complete admitted declaration determines eligibility.
use std::collections::{BTreeSet, HashMap};
use ukehi::term::{and, eq, imp, Bid, Op, Term};
use ukehi::{DefinitionBodies, Goal, Hyp};

#[derive(Clone, Copy)]
enum Form {
    Digits,
    Prefix,
}

fn observations<'a>(
    t: &'a Term,
    outer: &BTreeSet<Bid>,
    out: &mut Vec<(&'a Term, &'a [Term])>,
    fuel: &mut usize,
) {
    if *fuel == 0 || out.len() >= 64 {
        return;
    }
    *fuel -= 1;
    match t {
        Term::Infix(Op::And, a, b) => {
            observations(a, outer, out, fuel);
            observations(b, outer, out, fuel);
        }
        Term::App(f, xs)
            if matches!(f.as_ref(), Term::SpecFn { .. })
                && matches!(xs.len(), 3 | 5)
                && super::cases::closed_outer(t, outer, None, &mut 256) =>
        {
            out.push((f, xs));
        }
        _ => {}
    }
}

fn equality(a: &Term, b: &Term) -> Term {
    if a == b {
        Term::True
    } else {
        eq(a.clone(), b.clone())
    }
}

pub(super) fn strengthen(g: &Goal, defs: &DefinitionBodies) -> Result<Goal, String> {
    let outer = g.binders.iter().map(|b| b.bv.id).collect();
    let mut apps = Vec::new();
    let mut fuel = 8192;
    for h in &g.hyps {
        observations(&h.term, &outer, &mut apps, &mut fuel);
    }
    let mut validated = HashMap::new();
    let mut additional = Vec::new();
    for (i, &(f, xs)) in apps.iter().enumerate() {
        let Term::SpecFn { module, name } = f else {
            continue;
        };
        for &(other, ys) in &apps[..i] {
            if other != f || xs == ys || xs.len() != ys.len() {
                continue;
            }
            let shape = *validated.entry(f).or_insert_with(|| match xs.len() {
                3 if defs.radix_codec_radix(module, name).is_some() => Some(Form::Digits),
                5 if defs.prefix_codec(module, name).is_some() => Some(Form::Prefix),
                _ => None,
            });
            let mut same_input = and(equality(&xs[0], &ys[0]), equality(&xs[1], &ys[1]));
            let determined = match shape {
                Some(Form::Digits) => equality(&xs[2], &ys[2]),
                Some(Form::Prefix) => {
                    same_input = and(same_input, equality(&xs[3], &ys[3]));
                    and(equality(&xs[2], &ys[2]), equality(&xs[4], &ys[4]))
                }
                None => continue,
            };
            let result = imp(same_input, determined);
            if result == Term::True || additional.contains(&result) {
                continue;
            }
            additional.push(result);
            if additional.len() >= 64 {
                return Err("native proof limit: codec pairs".into());
            }
        }
    }
    if additional.is_empty() {
        return Err("no matching positive canonical codec observations".into());
    }
    let mut goal = g.clone();
    goal.hyps.extend(additional.into_iter().map(|term| Hyp {
        term,
        origin: "uniqueness of a canonical encoding".into(),
    }));
    Ok(goal)
}
