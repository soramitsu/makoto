//! Make the strongest postcondition of a finite sequence of contract
//! applications explicit in a rules-2 sequent. No assertion truth value
//! participates in the forward transfer or the selection of equations.
use crate::{
    model::*,
    names::{shape, R},
    render::*,
    symex::*,
    term::*,
};
use makoto_base::Span;
use makoto_core::*;
use makoto_interp::{CheckedCases, Value};
use std::collections::{BTreeMap, BTreeSet};

pub(crate) const MODEL_ORIGIN: &str = "projected states from checked contract models";
pub(crate) const ORIGIN: &str = "projected states from finite contract cases";

fn reads(prop: &Spec, set: &mut BTreeSet<usize>) {
    match &prop.kind {
        SpecKind::Local(l) => {
            set.insert(l.index());
        }
        SpecKind::Forall(bs, _) | SpecKind::Exists(bs, _) => {
            for b in bs {
                if let Some(range) = &b.range {
                    reads(&range.0, set);
                    reads(&range.1, set);
                }
            }
        }
        _ => {}
    }
    for child in spec_children(prop) {
        reads(child, set);
    }
}

/// Remember the versions at the actual program point, before assuming the
/// assertion, including both endpoints of every bounded quantifier.
pub(crate) fn bindings(prop: &Spec, st: &State) -> BTreeMap<usize, Term> {
    let mut used = BTreeSet::new();
    reads(prop, &mut used);
    used.into_iter()
        .filter_map(|i| Some((i, st.cur.get(i)?.clone()?)))
        .collect()
}

fn literal(p: &Program, v: &Value, ty: &Ty, span: Span) -> R<Term> {
    let err = || shape(span, "unsupported contract case projection");
    if !makoto_interp::fits(p, v, ty) {
        return Err(err());
    }
    Ok(match (ty.base(p), v) {
        (Ty::Unit, _) => Term::Unit,
        (Ty::Bool, Value::Bool(b)) => {
            if *b {
                Term::BTrue
            } else {
                Term::BFalse
            }
        }
        (Ty::Int(_), _) => Term::Int(v.as_big().ok_or_else(err)?.0),
        (Ty::BigInt | Ty::BigUint, Value::BigInt(n, _)) => Term::Int((**n).clone()),
        (Ty::Array(t, _) | Ty::Slice(t), Value::Array(xs)) => {
            if xs.len() >= 16 && xs.iter().all(|x| x == &xs[0]) {
                return Ok(app(
                    Term::Const("List.replicate"),
                    vec![nat(xs.len()), literal(p, &xs[0], t, span)?],
                ));
            }
            let vs = xs
                .iter()
                .map(|x| literal(p, x, t, span))
                .collect::<R<Vec<_>>>()?;
            Term::ListLit(carrier(p, t, span)?, vs)
        }
        (Ty::Struct(id), Value::Struct(_, xs)) => {
            let mut fields = vec![];
            for (i, x) in xs.iter().enumerate() {
                let (name, t) = field_name(p, *id, i as u32, span)?;
                fields.push((name, literal(p, x, &t, span)?));
            }
            Term::StructLit(carrier(p, ty, span)?, fields)
        }
        (Ty::Option(t), Value::Option(None)) => Term::NoneLit(carrier(p, t, span)?),
        (Ty::Option(t), Value::Option(Some(x))) => app1("some", literal(p, x, t, span)?),
        (Ty::Enum(id), Value::Enum(_, k)) => variant_term(p, *id, *k, span)?,
        (Ty::Enum(id), Value::Variant(_, k, xs)) => {
            let ts = enum_def(p, *id, span)?.payload(*k);
            let vs = xs
                .iter()
                .zip(ts)
                .map(|(x, t)| literal(p, x, t, span))
                .collect::<R<Vec<_>>>()?;
            variant_value(p, *id, *k, vs, span)?
        }
        _ => return Err(err()),
    })
}

fn union(mut rows: Vec<Term>) -> Term {
    match rows.len() {
        0 => Term::False,
        1 => rows.pop().unwrap(),
        n => {
            let rhs = rows.split_off(n / 2);
            infix(Op::Or, union(rows), union(rhs))
        }
    }
}

pub(crate) fn strengthen(ex: &mut Exec, id: FnId, cases: &CheckedCases<'_>) -> R<()> {
    if ex.case_bindings.is_empty() {
        return Ok(());
    }
    let locals = ex
        .case_bindings
        .iter()
        .map(|(&site, vars)| (site, vars.keys().copied().collect()))
        .collect();
    let Some((states, modeled)) = cases.project(id, &locals) else {
        return Ok(());
    };
    for draft in &mut ex.drafts {
        if draft.class != Class::Assert {
            continue;
        }
        let Key::Site(site) = draft.key else { continue };
        let Some(vars) = ex.case_bindings.get(&site) else {
            continue;
        };
        let Some(paths) = states.get(&site) else {
            continue;
        };
        let mut alternatives = vec![];
        for path in paths {
            let mut equalities = vec![];
            for (i, value) in path {
                let var = vars
                    .get(i)
                    .ok_or_else(|| shape(draft.span, "unbound contract case local"))?;
                equalities.push(eq(
                    var.clone(),
                    literal(ex.p, value, &ex.locals[*i].ty, draft.span)?,
                ));
            }
            alternatives.push(conj_keep(equalities));
        }
        let term = union(alternatives);
        if !term.is_true() {
            draft.goal.hyps.push(Hyp {
                term,
                origin: if modeled { MODEL_ORIGIN } else { ORIGIN }.into(),
            });
        }
    }
    Ok(())
}
