//! Select small dependency chains for independently checked result properties.
//! Selection itself establishes nothing. Every earlier lemma must discharge
//! its own return paths without using any later lemma.
use super::{DefinitionBodies, Fuel, LIMIT, R};
use crate::term::{Bid, Term};
use std::collections::BTreeMap;
type Name = (String, String);

// Find a named array supplying an actual len/get in the caller. A name
// selects a property to prove; no result property follows from its type.
pub(super) fn arrays(t: &Term, out: &mut Vec<Name>, fuel: &mut Fuel, d: usize) -> R<()> {
    fuel.visit(d)?;
    match t {
        Term::App(f, args)
            if matches!(f.as_ref(), Term::Const("Makoto.Seq.len" | "Makoto.Seq.get")) =>
        {
            if let Some(list) = args.first() {
                returns(list, &mut BTreeMap::new(), out, fuel, d + 1)?;
            }
        }
        Term::Infix(_, a, b) => {
            arrays(a, out, fuel, d + 1)?;
            arrays(b, out, fuel, d + 1)?;
        }
        Term::Forall(_, _, p) | Term::Not(p) => arrays(p, out, fuel, d + 1)?,
        _ => {}
    }
    Ok(())
}

fn returns<'a>(
    t: &'a Term,
    env: &mut BTreeMap<Bid, &'a Term>,
    out: &mut Vec<Name>,
    fuel: &mut Fuel,
    d: usize,
) -> R<()> {
    fuel.visit(d)?;
    match t {
        Term::Var(id) => {
            if let Some(value) = env.get(id).copied() {
                returns(value, env, out, fuel, d + 1)?;
            }
        }
        Term::Let(b, _, value, body) => {
            if env.insert(b.id, value).is_some() {
                return Err(LIMIT.into());
            }
            returns(body, env, out, fuel, d + 1)?;
            env.remove(&b.id);
        }
        Term::Ite(_, a, b)
        | Term::CIte(_, _, a, b)
        | Term::Dite(_, _, a, b)
        | Term::CDite(_, _, _, a, b) => {
            returns(a, env, out, fuel, d + 1)?;
            returns(b, env, out, fuel, d + 1)?;
        }
        Term::App(f, args) => match (&**f, args.as_slice()) {
            (Term::SpecFn { module, name }, _) => {
                let key = (module.clone(), name.clone());
                if !out.contains(&key) {
                    out.push(key);
                }
            }
            (Term::Const("Makoto.Seq.update"), [s, _, v]) => {
                returns(s, env, out, fuel, d + 1)?;
                returns(v, env, out, fuel, d + 1)?;
            }
            (Term::Const("Makoto.Seq.get"), [s, _]) => returns(s, env, out, fuel, d + 1)?,
            _ => {}
        },
        Term::StructLit(_, xs) => {
            for (_, x) in xs {
                returns(x, env, out, fuel, d + 1)?;
            }
        }
        Term::ListLit(_, xs) => {
            for x in xs {
                returns(x, env, out, fuel, d + 1)?;
            }
        }
        Term::Proj(x, _) => returns(x, env, out, fuel, d + 1)?,
        _ => {}
    }
    Ok(())
}

pub(super) fn order<'a>(
    defs: &'a DefinitionBodies,
    key: &'a Name,
    done: &mut Vec<&'a Name>,
    visiting: &mut Vec<&'a Name>,
    fuel: &mut Fuel,
) -> R<()> {
    if done.contains(&key) {
        return Ok(());
    }
    if done.len() + visiting.len() >= 6 || visiting.contains(&key) {
        return Err(LIMIT.into());
    }
    let body = defs
        .declaration_body(&key.0, &key.1)
        .ok_or("missing result-property declaration")?;
    let mut names = vec![];
    returns(&body.term, &mut BTreeMap::new(), &mut names, fuel, 0)?;
    visiting.push(key);
    for name in names {
        if &name == key {
            if defs.recursive_body(&key.0, &key.1).is_none() {
                return Err("cycle in nonrecursive result property".into());
            }
            continue;
        }
        if let Some((prior, _)) = defs.induction.0.get_key_value(&name) {
            order(defs, prior, done, visiting, fuel)?;
        }
    }
    visiting.pop();
    done.push(key);
    Ok(())
}
