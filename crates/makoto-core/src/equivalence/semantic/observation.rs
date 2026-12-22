//! Resolve final-state observations once against the checked entry signatures.
//! The argument number is shared. Local IDs belong to their respective frames.
use super::{Bit, Checker, Frame, Scope, Value};
use crate::{Func, LocalId, ParamMode, Program, Ty, TypeDef};
use std::collections::BTreeSet;

pub(super) struct Observation {
    left: LocalId,
    right: LocalId,
    path: Vec<usize>,
}

impl Observation {
    fn read<'a>(&self, frame: &'a Frame<'_>, id: LocalId) -> Option<&'a Value> {
        let mut value = frame.get(id)?;
        for &index in &self.path {
            let Value::Parts(parts) = value else {
                return None;
            };
            value = parts.get(index)?;
        }
        Some(value)
    }

    pub(super) fn check(
        &self,
        cx: &mut Checker,
        live: Bit,
        left: &Frame<'_>,
        right: &Frame<'_>,
    ) -> Option<()> {
        cx.charge(self.path.len())?;
        cx.equal(
            live,
            self.read(left, self.left)?,
            self.read(right, self.right)?,
        )
    }
}

fn index(text: &str) -> Option<usize> {
    if !text.bytes().all(|b| b.is_ascii_digit()) || (text.len() > 1 && text.starts_with('0')) {
        return None;
    }
    text.parse().ok()
}

pub(super) fn resolve(
    cx: &mut Checker,
    p: &Program,
    [left, right]: [&Func; 2],
    scope: Scope<'_>,
) -> Option<Vec<Observation>> {
    let paths = match scope {
        Scope::Full => {
            let all = left
                .params
                .iter()
                .zip(&right.params)
                .filter(|(a, _)| a.mode == ParamMode::RefMut)
                .map(|(a, b)| Observation {
                    left: a.local,
                    right: b.local,
                    path: vec![],
                });
            return Some(all.collect());
        }
        Scope::ReturnValue => return Some(vec![]),
        Scope::Observational([]) => return None,
        Scope::Observational(paths) => paths,
    };
    let mut seen = BTreeSet::new();
    let mut observations = Vec::new();
    for text in paths {
        cx.charge(text.len())?;
        if !seen.insert(text) {
            return None;
        }
        let mut parts = text.split('.');
        let arg = index(parts.next()?)?;
        let a = left.params.get(arg)?;
        let b = right.params.get(arg)?;
        if a.mode != ParamMode::RefMut || b.mode != ParamMode::RefMut {
            return None;
        }
        let mut ty = &left.locals.get(a.local.index())?.ty;
        let mut path = Vec::new();
        for part in parts {
            match ty {
                Ty::Struct(id) => {
                    let TypeDef::Struct(s) = p.ty(*id) else {
                        return None;
                    };
                    cx.charge(s.fields.len())?;
                    let i = s.fields.iter().position(|field| field.name == part)?;
                    path.push(i);
                    ty = &s.fields[i].ty;
                }
                Ty::Array(element, len) => {
                    let i = index(part)?;
                    if i >= *len as usize {
                        return None;
                    }
                    path.push(i);
                    ty = element;
                }
                // An option can be observed as a whole. Its payload only
                // has a value under Some, which Checker::equal handles.
                _ => return None,
            }
        }
        observations.push(Observation {
            left: a.local,
            right: b.local,
            path,
        });
    }
    Some(observations)
}
